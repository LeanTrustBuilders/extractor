import MeaningGraph
import TrustAnnotations
import TrustExtractor.Util
import TrustExtractor.Axioms

/-!
# Restored hashes: what a declaration's meaning hash would be if its certified roots had not changed

In an environment holding a library and the bridges of a dependency's update (mathlib-bridges:
goals stated by TrustAnnotations' `bridge_import`, each with the old meaning hash of a rewritten
declaration, and `@[bridge]` theorems proving them), the facet `bridge.restored` gives each project
declaration resting on a proved root the meaning hash it has when each such root keeps its old hash
(`MeaningGraph.Hash.Walk.restore`). When that is a record's hash, the declaration differs from the
version the record was made on only at those roots, whose old and new versions are proved equal, or
for a structure proved to correspond: an evidence store can carry the record (S3).

A root counts when its bridge rests on Lean's standard axioms only and its `OLD` copy has, here, the
old hash its goal records: the copy is the old version itself. Each has a relation:

* `defeq` when its old and new versions are definitionally equal (checked with a bounded budget): a
  carry through such roots alone is exact;
* `eq` when they are proved equal otherwise: a carry rests on congruence;
* `up-to` for a structure: the two have the same data fields and equivalent `Prop` fields, and its
  constructor and recursor keep their positions in its block: a carry rests on transport along that
  correspondence. A declaration that matches on the structure binds its `Prop` fields with their
  types, and is not restored.

**A characterization is the other certificate.** A theorem that says, for every argument of `d` and with no
other assumption, which object `d args` is (`∀ args x, x = d args ↔ P x args`, `∀ args, d args = e`,
`∀ args, d args ↔ P`, `∀ args x, x ∈ d args ↔ P x` for a set: TrustAnnotations' `totalCharacterization?`),
on Lean's standard axioms, says that `d args` is the one object with the property `P`. Its **property hash**
(`MeaningGraph.Hash.Walk.propertyHash?`, `ltb-property/1`) is its meaning hash with a marker in the place
of `d`; there is none when `P` rests on `d`. The facet `characterization.property` records it, with
`d`'s meaning hash, in every dataset. Given the dataset of an earlier version (`--characterized`),
a definition whose characterization here has the property hash of one there is equal to its earlier
version, however it was rewritten, and keeps its old hash like a bridged one. The property is hashed
with the roots certified before keeping their old hashes, in rounds, so that no definition is certified
by way of itself. The relation is `eq`, or `up-to` when the property rests on a root that is.

A row's relation is the weakest of its roots'.
-/

namespace TrustExtractor.Restored

open Lean Meta MeaningGraph.Hash

/-- What a root certified by a characterization has besides. -/
structure Characterized where
  /-- The property hash, the same in both versions. -/
  property : UInt64
  /-- Where the old version is characterized: `{repo, commit}`. -/
  source : Json
  /-- The roots its property rests on. -/
  on : Array Name

/-- A rewritten declaration whose old and new versions are proved equal, or for a structure,
corresponding. -/
structure Root where
  of : Name
  oldHash : UInt64
  /-- The theorem: the bridge, or the characterization. -/
  thm : Name
  /-- `defeq`, `eq`, or `up-to` for a structure and what is characterized over one. -/
  relation : String
  /-- For a root certified by a characterization. -/
  characterized : Option Characterized := none

def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- A 64-bit hash from its 16 hexadecimal digits. -/
def parseHex16 (s : String) : Option UInt64 := do
  guard (s.length == 16)
  let n ← s.foldl (init := some 0) fun acc c => do
    let a ← acc
    let d ← if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
      else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10) else none
    return a * 16 + d
  return n.toUInt64

/-- The weakest of some relations: `up-to`, then `eq`, then `defeq`. -/
def weakest (rels : Array String) : String :=
  if rels.contains "up-to" then "up-to" else if rels.contains "eq" then "eq" else "defeq"

/-- A goal as `bridge_import` records it. -/
structure Goal where
  of : Name
  old : Name
  oldHash : UInt64
  relation : String

/-- The bridged roots of the environment: each goal with an old hash that a `@[bridge]` theorem among
`within`, resting on Lean's standard axioms, proves, whose `OLD` copy has that hash here, once per
declaration. -/
def roots (env : Environment) (within : Name → Bool) (defeqHeartbeats : Nat := 200000) : IO (Array Root) := do
  let es := TrustAnnotations.entries env
  let mut goals : Std.HashMap Name Goal := {}
  for e in es do
    if e.attr == `bridge_goal then
      let some p := (Json.parse e.payload).toOption | continue
      let (.ok of, .ok old, .ok h) := (p.getObjValAs? String "of", p.getObjValAs? String "old",
        p.getObjValAs? String "oldHash") | continue
      let some oldHash := parseHex16 h | continue
      let relation := (p.getObjValAs? String "relation").toOption.getD "eq"
      goals := goals.insert e.decl { of := of.toName, old := old.toName, oldHash := oldHash, relation := relation }
  let mut bridges : Array (Goal × Name) := #[]
  for b in es do
    unless b.attr == `bridge && within b.decl do continue
    let some g := ((Json.parse b.payload).toOption.bind fun p => (p.getObjValAs? String "goal").toOption) | continue
    let some goal := goals.get? g.toName | continue
    bridges := bridges.push (goal, b.decl)
  let mut proved : Array (Goal × Name) := #[]
  for ((goal, bridge), axs) in bridges.zip (← collectAxiomsOf env (bridges.map (·.2))) do
    if proved.any (·.1.of == goal.of) then continue
    unless axs.all standardAxioms.contains do continue
    proved := proved.push (goal, bridge)
  -- the old copies, hashed here
  let w ← runMetaM env ((Walk.new env).visit (proved.map (·.1.old) |>.filter env.contains))
  let mut out : Array Root := #[]
  for (g, bridge) in proved do
    unless w.meaning? g.old == some g.oldHash do continue
    if g.relation == "up-to" then
      unless (env.find? g.of).any (· matches .inductInfo _) do continue
      out := out.push { of := g.of, oldHash := g.oldHash, thm := bridge, relation := "up-to" }
    else
      let defeq ← runMetaM env do
        let some info := env.find? g.of | return false
        let us := info.levelParams.map Level.param
        try
          withTheReader Core.Context (fun c => { c with maxHeartbeats := defeqHeartbeats * 1000 }) do
            withTransparency .default <| isDefEq (mkConst g.old us) (mkConst g.of us)
        catch _ => return false
      out := out.push { of := g.of, oldHash := g.oldHash, thm := bridge
                        relation := if defeq then "defeq" else "eq" }
  return out

/-! ## Characterizations -/

/-- The theorems of `env` that characterize a definition totally, on Lean's standard axioms, each with
its definition. Read off the statements: the annotation says which theorems to read. -/
def totalCharacterizations (env : Environment) (keep : Name → Name → Bool) : IO (Array (Name × Name)) := do
  let mut out := #[]
  for e in TrustAnnotations.charEntries env do
    unless e.role == .theorem && keep e.declName e.target do continue
    let some info := env.find? e.declName | continue
    let target? ← runMetaM env (TrustAnnotations.totalCharacterization? info.type)
    unless target? == some e.target do continue
    out := out.push (e.declName, e.target)
  let axioms ← collectAxiomsOf env (out.map (·.1))
  return (out.zip axioms).filterMap fun (c, axs) =>
    if axs.all standardAxioms.contains then some c else none

/-- The facet `characterization.property`: for each of the theorems `owned` that characterizes a definition
totally by a property that does not rest on it, the definition, its meaning hash and the property hash.
`walk` has visited the theorems. -/
def propertyRows (env : Environment) (walk : Walk) (owned : Name → Bool) : IO (Array Json) := do
  return (← totalCharacterizations env fun t _ => owned t).filterMap fun (t, d) => do
    let property ← walk.propertyHash? t d
    let meaning ← walk.meaning? d
    some (Json.mkObj [("decl", toJson t.toString), ("of", toJson d.toString),
      ("meaning", toJson (hex16 meaning)), ("property", toJson (hex16 property))])

/-- A definition as an earlier version characterizes it. -/
structure OldCharacterization where
  of : Name
  meaning : UInt64
  property : UInt64
  source : Json

/-- The characterizations recorded in the dataset `dir` of an earlier version. -/
def readCharacterizations (dir : System.FilePath) : IO (Array OldCharacterization) := do
  let metaJson ← IO.ofExcept (Json.parse (← IO.FS.readFile (dir / "meta.json")))
  let hasher (k : String) : String :=
    ((metaJson.getObjVal? "hasher").bind (·.getObjValAs? String k)).toOption.getD ""
  for (k, here) in [("meaning", Rule.meaning.name), ("property", propertyHasherName)] do
    unless hasher k == here do
      throw <| IO.userError s!"--characterized {dir}: its {k} hashes are by `{hasher k}`, not `{here}`: \
        extract it again with this trust-extract"
  let library := (metaJson.getObjVal? "library").toOption.getD .null
  let source := Json.mkObj <| ["repo", "commit"].filterMap fun k =>
    (library.getObjVal? k).toOption.map (k, ·)
  let file := dir / "facets" / "characterization.property.jsonl"
  unless ← file.pathExists do return #[]
  (← IO.FS.lines file).filterMapM fun line => do
    if line.trimAscii.isEmpty then return none
    let j ← IO.ofExcept (Json.parse line)
    let str (k : String) := (j.getObjValAs? String k).toOption.getD ""
    let (some meaning, some property) := (parseHex16 (str "meaning"), parseHex16 (str "property"))
      | throw <| IO.userError s!"{file}: no hashes in {line}"
    return some { of := (str "of").toName, meaning, property, source }

/-- `roots`, and the definitions that characterizations certify with them: those whose characterization
here, a theorem among `within`, has the property hash that one of `old` has, hashed with the roots found so far keeping their old
hashes. In rounds: a root's property rests only on roots of the rounds before. A definition that has its
old hash already, by not having changed or by the roots under it, needs no certificate. -/
def withCharacterized (env : Environment) (fresh : Walk) (roots : Array Root)
    (old : Array OldCharacterization) (within : Name → Bool) : IO (Array Root) := do
  let byOf : Std.HashMap Name (Array OldCharacterization) :=
    old.foldl (fun m o => m.insert o.of ((m.getD o.of #[]).push o)) {}
  let mut pending ← totalCharacterizations env fun t d =>
    within t && byOf.contains d && !roots.any (·.of == d)
  let mut roots := roots
  while !pending.isEmpty do
    let w ← runMetaM env ((fresh.restore (roots.map fun r => (r.of, r.oldHash))).visit
      (pending.flatMap fun (t, d) => #[t, d]))
    let relationOf : Std.HashMap Name String := roots.foldl (fun m r => m.insert r.of r.relation) {}
    let targets : Std.HashSet Name := roots.foldl (·.insert ·.of) {}
    let reach := w.reaching targets (pending.map (·.1))
    let mut found : Array Root := #[]
    let mut left := #[]
    for (t, d) in pending do
      let olds := byOf.getD d #[]
      if olds.any (w.meaning? d == some ·.meaning) || found.any (·.of == d) then continue
      let property? := w.propertyHash? t d
      match olds.find? (some ·.property == property?) with
      | some o =>
        let on := reach.getD t #[]
        found := found.push { of := d, oldHash := o.meaning, thm := t
                              relation := weakest (#["eq"] ++ on.filterMap relationOf.get?)
                              characterized := some { property := o.property, source := o.source, on } }
      | none => left := left.push (t, d)
    if found.isEmpty then break
    roots := roots ++ found
    pending := left.filter fun (_, d) => !found.any (·.of == d)
  return roots

/-- A root as a row lists it: `{theorem, of, oldHash, relation}`, and for a characterization the
`property` hash and where the old version is characterized (`from`). -/
def Root.toJson (r : Root) : Json :=
  Json.mkObj <| [("theorem", Lean.toJson r.thm.toString), ("of", Lean.toJson r.of.toString),
      ("oldHash", Lean.toJson (hex16 r.oldHash)), ("relation", Lean.toJson r.relation)] ++
    match r.characterized with
    | some c => [("property", Lean.toJson (hex16 c.property)), ("from", c.source)]
    | none => []

/-- The facet's rows: each of `names` resting on a certified root, with its restored meaning hash, the
weakest relation of the roots it rests on, and those roots, the bridged and the characterized, with those
that the properties of the characterized ones rest on. `walk` is the walk that hashed them, `fresh` a
walk not yet visited, under the same rule. -/
def rows (env : Environment) (fresh walk : Walk) (names : Array Name) (rs : Array Root) :
    IO (Array Json) := do
  if rs.isEmpty then return #[]
  let w ← runMetaM env ((fresh.restore (rs.map fun r => (r.of, r.oldHash))).visit names)
  let targets : Std.HashSet Name := rs.foldl (·.insert ·.of) {}
  let reach := w.reaching targets names
  -- in the order of `rs`, where what a property rests on comes before it
  let index : Std.HashMap Name Nat := rs.zipIdx.foldl (fun m (r, i) => m.insert r.of i) {}
  let under : Array (Std.HashSet Nat) := rs.foldl (init := #[]) fun acc r =>
    acc.push <| ((r.characterized.map (·.on)).getD #[]).foldl (init := ({} : Std.HashSet Nat).insert acc.size)
      fun s n => match index.get? n with
        | some i => (acc.getD i {}).fold (·.insert ·) s
        | none => s
  return names.filterMap fun n => do
    let restored ← w.meaning? n
    let now ← walk.meaning? n
    guard (restored != now)
    let ids : Std.HashSet Nat := (reach.getD n #[]).foldl (init := {}) fun s m =>
      match index.get? m with
      | some i => (under.getD i {}).fold (·.insert ·) s
      | none => s
    let used := (ids.toArray.filterMap (rs[·]?)).qsort (·.of.toString < ·.of.toString)
    some (Json.mkObj [("decl", toJson n.toString), ("hash", toJson (hex16 restored)),
      ("relation", toJson (weakest (used.map (·.relation)))),
      ("bridges", Json.arr ((used.filter (·.characterized.isNone)).map Root.toJson)),
      ("characterizations", Json.arr ((used.filter (·.characterized.isSome)).map Root.toJson))])

/-- The modules `mods` and all they import. -/
def importedBy (env : Environment) (mods : Array Name) : Std.HashSet Name := Id.run do
  let mut seen : Std.HashSet Name := {}
  let mut todo := mods
  while !todo.isEmpty do
    let m := todo.back!
    todo := todo.pop
    if seen.contains m then continue
    seen := seen.insert m
    if let some i := env.getModuleIdx? m then
      todo := todo ++ env.header.moduleData[i.toNat]!.imports.map (·.module)
  return seen

/-- The certified roots of the environment, by the theorems of the modules `within`: those their bridges
prove, and those their characterizations certify with those of the datasets `characterized`. Every part of an extraction imports
these modules, so that the dataset does not depend on how it was split. -/
def allRoots (env : Environment) (fresh : Walk) (characterized : Array System.FilePath)
    (within : Std.HashSet Name) : IO (Array Root) := do
  let mut old := #[]
  for dir in characterized do old := old ++ (← readCharacterizations dir)
  let within (t : Name) := (MeaningGraph.moduleNameOf env t).any within.contains
  withCharacterized env fresh (← roots env within) old within

/-- `trust-extract bridge-restored`: the restored hashes of named declarations, with their current
meaning hashes and the certified roots of the environment, as JSON. -/
def run (imports : Array Name) (namesFile out : System.FilePath) (characterized : Array System.FilePath) :
    IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules (imports.map ({ module := · })) {} (loadExts := true)
  let names : Array String ← IO.ofExcept (fromJson? (← IO.ofExcept (Json.parse (← IO.FS.readFile namesFile))))
  let names := names.map String.toName |>.filter env.contains
  let rs ← allRoots env (Walk.new env) characterized (importedBy env imports)
  let walk ← runMetaM env ((Walk.new env).visit names)
  let rows ← rows env (Walk.new env) walk names rs
  IO.FS.writeFile out (Json.mkObj [("roots", Json.arr (rs.map Root.toJson)),
    ("now", Json.mkObj (names.toList.map fun n => (n.toString, toJson ((walk.meaning? n).map hex16)))),
    ("restored", Json.arr rows)]).pretty
  let k := (rs.filter (·.characterized.isSome)).size
  IO.println s!"{rs.size - k} bridged roots, {k} characterized; {rows.size} of {names.size} declarations rest on them"

end TrustExtractor.Restored
