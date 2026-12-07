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

checked_prop seven_budget_forces_three_four "∀ (l : List Nat), (∀ k ∈ l, k ≤ 4) → l.length = 22 → l.sum = 70 → (l.map (fun k => if k = 3 then 1 else if k = 4 then 4 else 0)).sum ≤ 35 → (∀ k ∈ l, k = 3 ∨ k = 4) ∧ (l.map (fun k => if k = 4 then 1 else 0)).sum = 4" "by\n  let t := fun k : Nat => if k = 3 then 1 else if k = 4 then 4 else 0\n  let e := fun k : Nat => if k = 3 ∨ k = 4 then 0 else 1\n  have haux : ∀ l : List Nat, (∀ k ∈ l, k ≤ 4) → 3*l.sum + (l.map e).sum ≤ 8*l.length + (l.map t).sum := by\n    intro l\n    induction l with\n    | nil => simp\n    | cons k l ih =>\n      intro h\n      have hk := h k (by simp)\n      have hl := ih (fun j hj => h j (by simp [hj]))\n      have hb : 3*k + e k ≤ 8 + t k := by\n        have hh : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 := by omega\n        rcases hh with h | h | h | h | h <;> subst k <;> decide\n      simp only [List.sum_cons, List.length_cons, List.map_cons]\n      omega\n  have hzero : ∀ l : List Nat, (l.map e).sum = 0 → ∀ k ∈ l, k = 3 ∨ k = 4 := by\n    intro l\n    induction l with\n    | nil => simp\n    | cons k l ih =>\n      intro h j hj\n      simp only [List.map_cons, List.sum_cons] at h\n      simp only [List.mem_cons] at hj\n      rcases hj with rfl | hj\n      · by_cases he : j = 3 ∨ j = 4\n        · exact he\n        · simp [e, he] at h\n      · exact ih (by omega) j hj\n  have hcount : ∀ l : List Nat, (∀ k ∈ l, k = 3 ∨ k = 4) → l.sum = 3*l.length + (l.map (fun k => if k = 4 then 1 else 0)).sum := by\n    intro l\n    induction l with\n    | nil => simp\n    | cons k l ih =>\n      intro h\n      have hk := h k (by simp)\n      have hl := ih (fun j hj => h j (by simp [hj]))\n      rcases hk with rfl | rfl <;> simp <;> omega\n  intro l hb hn hs ht\n  change (l.map t).sum ≤ 35 at ht\n  have h := haux l hb\n  have hg := hzero l (by omega)\n  exact ⟨hg, by have := hcount l hg; omega⟩"
#print axioms seven_budget_forces_three_four
