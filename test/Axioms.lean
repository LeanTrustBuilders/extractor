import TrustExtractor.Axioms

/-!
`collectAxiomsOf` against `Lean.collectAxioms`, on the declarations of this file (axioms, `sorry`, an
axiom behind a type, mutual types, `unsafe` definitions that call each other, a structure) and on a
sample of Lean's own library, asked together and in reverse order: with one walk for all of them, an
answer must not depend on what was asked before.

Run by `test/run.sh`: `lake env lean --run test/Axioms.lean`.
-/

open Lean

namespace AxiomsTest

axiom A : Prop
axiom a : A
axiom B : A → Prop
axiom b : B a

mutual
inductive Even : Nat → Prop
  | zero : A → Even 0
  | succ {n} : Odd n → Even (n + 1)
inductive Odd : Nat → Prop
  | succ {n} : Even n → Odd (n + 1)
end

-- not mutual but in name: only `Right` rests on `a`
mutual
inductive Left | mk
inductive Right | mk (h : B a)
end

mutual
unsafe def ping (n : Nat) : Nat := if n = 0 then 0 else pong (n - 1)
unsafe def pong (n : Nat) : Nat := have := b; if n = 1 then 1 else ping (n - 1)
end

structure S where
  n : Nat
  h : B a

theorem odd_one : Odd 1 := .succ (.zero a)
theorem usesB : B a ∧ True := ⟨b, trivial⟩
theorem unfinished : A ∧ 1 + 1 = 2 := ⟨sorry, rfl⟩
theorem usesUnfinished : 1 + 1 = 2 := unfinished.2
theorem clean : 1 + 1 = 2 := rfl

end AxiomsTest

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules
    #[{ module := `Init, importAll := true }, { module := `Std.Data.HashMap, importAll := true }] {}
    (level := .private)
  let names := env.constants.fold (init := #[]) fun ns n _ => ns.push n
  let sample := (names.qsort Name.lt).zipIdx.filterMap fun (n, i) => if i % 400 == 0 then some n else none
  check env sample
  IO.println s!"ok: the axioms of {sample.size} declarations of Lean's library, as Lean.collectAxioms gives them"
where
  check (env : Environment) (names : Array Name) : IO Unit := do
    let forward ← TrustExtractor.collectAxiomsOf env names
    let backward := (← TrustExtractor.collectAxiomsOf env names.reverse).reverse
    unless forward == backward do throw <| IO.userError "the axioms depend on the order asked in"
    for n in names, axs in forward do
      let ctx : Core.Context := { fileName := "<test>", fileMap := default }
      let (want, _) ← (collectAxioms n : CoreM (Array Name)).toIO ctx { env }
      unless axs == want do
        throw <| IO.userError s!"{n}: {axs}, but Lean.collectAxioms gives {want}"

-- The declarations of this file.
run_cmd
  let env ← getEnv
  let names := env.constants.map₂.foldl (init := #[]) fun ns n _ => ns.push n
  main.check env names
  let axs ← TrustExtractor.collectAxiomsOf env
    #[``AxiomsTest.usesUnfinished, ``AxiomsTest.odd_one, ``AxiomsTest.Left, ``AxiomsTest.clean]
  unless axs == #[#[``sorryAx, ``AxiomsTest.A], #[``AxiomsTest.A, ``AxiomsTest.a], #[], #[]] do
    throwError "the axioms of this file's declarations: {axs}"
