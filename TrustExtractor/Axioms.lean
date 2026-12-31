import Lean

/-!
# The axioms of many declarations

`Lean.collectAxioms` answers for one declaration, from nothing: since Lean 4.38 it no longer reads the
axioms recorded in the imported modules, and walks everything the declaration rests on at each call,
Mathlib included (about a second). `collectAxiomsOf` answers for many declarations with one walk, in
which each constant is visited once.

The axioms of a constant are a set, kept as a bit mask over the axioms met so far. Constants that
depend on each other (an inductive type and its constructors, `unsafe` definitions) depend on the same
axioms, which are known when the walk is back at the first of them: this is Tarjan's algorithm for
strongly connected components, as in `Lean.collectAxioms`.
-/

namespace TrustExtractor

open Lean

namespace Axioms

structure State where
  /-- The axioms met, in the order of their bits. -/
  axioms : Array Name := #[]
  /-- The final masks. -/
  masks : Std.HashMap Name Nat := {}
  /-- The place on `stack` of each constant whose mask is not final. -/
  index : Std.HashMap Name Nat := {}
  /-- The constants visited whose masks are not final, in visit order. -/
  stack : Array Name := #[]
  /-- The mask of the constant being visited, so far. -/
  mask : Nat := 0
  /-- The lowest place on `stack` reached from the constant being visited. -/
  low : Nat := 0
  /-- The imported declarations met whose bodies are not loaded: the module system shows them as
  axioms. -/
  unloaded : Array Name := #[]

/-- The constants a constant depends on directly, as `Lean.collectAxioms` follows them. -/
def uses : ConstantInfo → Array Name
  | .axiomInfo v  => v.type.getUsedConstants
  | .defnInfo v   => v.type.getUsedConstants ++ v.value.getUsedConstants
  | .thmInfo v    => v.type.getUsedConstants ++ v.value.getUsedConstants
  | .opaqueInfo v => v.type.getUsedConstants ++ v.value.getUsedConstants
  | .inductInfo v => v.type.getUsedConstants ++ v.ctors
  | .ctorInfo v   => v.type.getUsedConstants
  | .recInfo v    => v.type.getUsedConstants
  | .quotInfo _   => #[]

/-- If `c` was met already, adds what is known of its axioms to the mask of the constant being
visited. -/
def seen? (c : Name) : StateM State Bool := modifyGet fun s =>
  if let some m := s.masks[c]? then (true, { s with mask := s.mask ||| m })
  else if let some i := s.index[c]? then (true, { s with low := min s.low i })
  else (false, s)

/-- Starts the visit of `c`; returns its place on the stack, with the mask and `low` of the constant
it is visited from. -/
def enter (c : Name) : StateM State (Nat × Nat × Nat) := modifyGet fun s =>
  let place := s.stack.size
  ((place, s.mask, s.low), { s with
    mask := 0, low := place, index := s.index.insert c place, stack := s.stack.push c })

/-- Ends the visit of the constant at `place`, back to the one with `mask` and `low`. If nothing below
it on the stack was reached, the masks of the constants from it on are final. (The state is taken
apart first: a fold that mentions it would hold it, and copy the table it fills.) -/
def leave (place mask low : Nat) : StateM State Unit :=
  modify fun { axioms, masks, index, stack, mask := m, low := l, unloaded } =>
    if l == place then
      let members := stack.extract place
      { axioms, unloaded, mask := mask ||| m, low := min low l
        masks := members.foldl (fun t c => t.insert c m) masks
        index := members.foldl (fun t c => t.erase c) index
        stack := stack.shrink place }
    else { axioms, unloaded, masks, index, stack, mask := mask ||| m, low := min low l }

/-- Adds the axioms `c` depends on to the mask of the constant being visited. -/
partial def visit (env : Environment) (c : Name) : StateM State Unit := do
  if ← seen? c then return
  let (place, mask, low) ← enter c
  let info? := env.checked.get.find? c
  if info? matches some (.axiomInfo _) then
    if (env.getModuleIdxFor? c).isSome && !(getOriginalConstKind? env c matches some .axiom) then
      modify fun s => { s with unloaded := s.unloaded.push c }
    else
      modify fun s => { s with mask := s.mask ||| (1 <<< s.axioms.size), axioms := s.axioms.push c }
  if let some info := info? then (uses info).forM (visit env)
  leave place mask low

end Axioms

/-- The axioms each of `names` depends on, transitively, as `Lean.collectAxioms` gives them (sorted by
`Name.lt`), in the order of `names`. Fails if a body they rest on is not loaded, as it does. -/
def collectAxiomsOf (env : Environment) (names : Array Name) : IO (Array (Array Name)) := do
  let (_, s) := (names.forM (Axioms.visit (env.setExporting false))).run {}
  unless s.unloaded.isEmpty do
    throw <| IO.userError s!"cannot collect axioms: the bodies of {s.unloaded.size} imported \
      declarations are not loaded, {s.unloaded[:5].toArray.toList} among them"
  return names.map fun n =>
    let mask := s.masks.getD n 0
    (s.axioms.zipIdx.filterMap fun (a, i) => if mask.testBit i then some a else none).qsort Name.lt

end TrustExtractor
