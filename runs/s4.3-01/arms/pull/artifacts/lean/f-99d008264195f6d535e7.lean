module
public meta import Lean
public import Frontier
public import Seed
open Frontier Baseline
open Lean Elab Command

public meta def readTerm (s : String) : CommandElabM (TSyntax `term) := do
  match Parser.runParserCategory (← getEnv) `term s with
  | .ok stx => pure ⟨stx⟩
  | .error msg => throwError "{msg}"

elab "checked_prop " id:ident ty:str body:str : command => do
  let t ← readTerm ty.getString
  let b ← readTerm body.getString
  elabCommand (← `(public theorem $id : $t := $b))

elab "checked_def " id:ident ty:str body:str : command => do
  let t ← readTerm ty.getString
  let b ← readTerm body.getString
  elabCommand (← `(public noncomputable def $id : $t := $b))

/-- Trace constants in the elaborated value, including saved local proofs and definitions. -/
elab "trace_use " decl:ident fact:ident : command => do
  let env ← getEnv
  let target ← resolveGlobalConstNoOverload fact
  let root ← resolveGlobalConstNoOverload decl
  let mut pending := [root]
  let mut seen : NameSet := {}
  while !pending.isEmpty do
    let name := pending.head!
    pending := pending.tail!
    if name == target then
      logInfo m!"dependency {decl.getId} true"
      return
    if !seen.contains name && (env.getModuleIdxFor? name).isNone then
      seen := seen.insert name
      if let some info := env.find? name then
        if let some value := info.value? (allowOpaque := true) then
          pending := value.getUsedConstants.toList ++ pending
  logInfo m!"dependency {decl.getId} false"

checked_prop seven_support_line_checked "∀ l : List Nat, l.length = 22 → l.sum = 70 → (l.map (fun k => if k = 4 then 4 else if k = 3 then 1 else 0)).sum ≤ 35 → (∀ k ∈ l, k ≤ 4) → ∀ k ∈ l, k = 3 ∨ k = 4" "by\n  let t : Nat → Nat := fun k => if k = 4 then 4 else if k = 3 then 1 else 0\n  have pt : ∀ k : Nat, k ≤ 4 → 3*k ≤ 8+t k ∧ (k ≤ 2 → 3*k+2 ≤ 8+t k) := by\n    intro k hk\n    have hh : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega\n    rcases hh with h|h|h|h|h <;> subst k <;> decide\n  have aux : ∀ l : List Nat, (∀ k ∈ l, k ≤ 4) → (3*l.sum ≤ 8*l.length+(l.map t).sum) ∧ (∀ k ∈ l, k ≤ 2 → 3*l.sum+2 ≤ 8*l.length+(l.map t).sum) := by\n    intro l\n    induction l with\n    | nil => simp\n    | cons a l ih =>\n      intro h\n      have hp := pt a (h a (by simp))\n      have hl := ih (fun k hk => h k (by simp [hk]))\n      rcases hp with ⟨hp, hpa⟩\n      rcases hl with ⟨hl, hla⟩\n      constructor\n      · simp only [List.sum_cons, List.length_cons, List.map_cons]\n        omega\n      · intro k hk hk2\n        rcases List.mem_cons.mp hk with rfl | hk\n        · have hh := hpa hk2\n          simp only [List.sum_cons, List.length_cons, List.map_cons]\n          omega\n        · have hh := hla k hk hk2\n          simp only [List.sum_cons, List.length_cons, List.map_cons]\n          omega\n  intro l hn hs ht h k hk\n  change (l.map t).sum ≤ 35 at ht\n  have hk4 := h k hk\n  by_contra! hh\n  have hk2 : k ≤ 2 := by omega\n  have bad := (aux l h).2 k hk hk2\n  omega"
#print axioms seven_support_line_checked
