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

checked_prop seven_budget_forces_three_four "∀ (xs : List Nat), (∀ k ∈ xs, k ≤ 7) → xs.length = 22 → xs.sum = 70 → (xs.map (fun k => [0,0,0,1,4,10,20,35][k]!)).sum ≤ 35 → (∀ k ∈ xs, k = 3 ∨ k = 4) ∧ xs.countP (· == 4) = 4" "by\n  intro xs hb hn hs ht\n  have aux : ∀ ys : List Nat, (∀ k ∈ ys, k ≤ 7) → 3 * ys.sum + (ys.countP (fun k => k != 3 && k != 4)) * 2 ≤ (ys.map (fun k => [0,0,0,1,4,10,20,35][k]!)).sum + 8 * ys.length := by\n    intro ys\n    induction ys with\n    | nil => decide\n    | cons k ys ih =>\n      intro h\n      have hk := h k (by simp)\n      have ht := ih (fun x hx => h x (by simp [hx]))\n      have hh : 3 * k + 2 * (if k != 3 && k != 4 then 1 else 0) ≤ [0,0,0,1,4,10,20,35][k]! + 8 := by\n        have e : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega\n        rcases e with e|e|e|e|e|e|e|e <;> subst k <;> decide\n      simp only [List.sum_cons, List.map_cons, List.countP_cons, List.length_cons]\n      omega\n  have h := aux xs hb\n  have hz : xs.countP (fun k => k != 3 && k != 4) = 0 := by omega\n  have hg : ∀ k ∈ xs, k = 3 ∨ k = 4 := by\n    intro k hk\n    have hf : (k != 3 && k != 4) = false := by\n      by_cases hp : (k != 3 && k != 4) = true\n      · have he := List.countP_pos_iff.mpr ⟨k, hk, hp⟩\n        omega\n      · cases he : (k != 3 && k != 4) <;> simp_all\n    simp at hf\n    exact hf\n  refine ⟨hg, ?_⟩\n  have eq : ∀ ys : List Nat, (∀ k ∈ ys, k = 3 ∨ k = 4) → ys.sum = 3 * ys.length + ys.countP (· == 4) := by\n    intro ys\n    induction ys with\n    | nil => decide\n    | cons k ys ih =>\n      intro hh\n      have hh' := ih (fun x hx => hh x (by simp [hx]))\n      rcases hh k (by simp) with e|e <;> subst k <;> simp [List.countP_cons] <;> omega\n  have he := eq xs hg\n  omega"
#print axioms seven_budget_forces_three_four
