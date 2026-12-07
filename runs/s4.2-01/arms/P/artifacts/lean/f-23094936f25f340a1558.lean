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

checked_prop localSevenMoment "∀ (l : List Nat), (∀ k ∈ l, k ≤ 4) → 3 * l.sum + 2 * (l.map (fun k => if k ≤ 2 then 1 else 0)).sum ≤ 8 * l.length + (l.map (fun k => if k = 4 then 4 else if k = 3 then 1 else 0)).sum" "by\n  intro l\n  induction l with\n  | nil => decide\n  | cons k l ih =>\n    intro h\n    have hk : k ≤ 4 := h k (by simp)\n    have ht : ∀ j ∈ l, j ≤ 4 := by\n      intro j hj\n      exact h j (List.mem_cons_of_mem _ hj)\n    have hi := ih ht\n    have hr : 3*k + 2*(if k ≤ 2 then 1 else 0) ≤ 8 + (if k = 4 then 4 else if k = 3 then 1 else 0) := by\n      by_cases h4 : k = 4\n      · simp [h4]\n      by_cases h3 : k = 3\n      · simp [h3]\n      have h2 : k ≤ 2 := by omega\n      simp [h2, h4, h3]\n      omega\n    simp only [List.sum_cons, List.map_cons, List.length_cons]\n    omega"
checked_prop sevenIntersectionHistogram "∀ (l : List Nat), (∀ k ∈ l, k ≤ 4) → l.length = 22 → l.sum = 70 → (l.map (fun k => if k = 4 then 4 else if k = 3 then 1 else 0)).sum ≤ 35 → (∀ k ∈ l, k = 3 ∨ k = 4) ∧ (l.map (fun k => if k = 4 then 1 else 0)).sum = 4" "by\n  have auxiliary : ∀ (l : List Nat), (l.map (fun k => if k ≤ 2 then 1 else 0)).sum = 0 → (∀ k ∈ l, k ≤ 4) → (∀ k ∈ l, k = 3 ∨ k = 4) ∧ l.sum = 3 * l.length + (l.map (fun k => if k = 4 then 1 else 0)).sum := by\n    intro l\n    induction l with\n    | nil => simp\n    | cons a l ih =>\n      intro hz hb\n      have ha := hb a (by simp)\n      have hl : ∀ k ∈ l, k ≤ 4 := by\n        intro k hk\n        exact hb k (by simp [hk])\n      simp only [List.map_cons, List.sum_cons] at hz\n      have ha' : ¬a ≤ 2 := by\n        intro h\n        simp [h] at hz\n      have hz' : (l.map (fun k => if k ≤ 2 then 1 else 0)).sum = 0 := by\n        simpa [ha'] using hz\n      obtain ⟨hm, hs⟩ := ih hz' hl\n      constructor\n      · intro k hk\n        simp only [List.mem_cons] at hk\n        rcases hk with rfl | hk\n        · omega\n        · exact hm k hk\n      · have e : a = 3 ∨ a = 4 := by omega\n        rcases e with rfl | rfl <;> simp only [List.sum_cons, List.length_cons, List.map_cons] <;> omega\n  intro l hb hn hs ht\n  have hm := localSevenMoment l hb\n  have hz : (l.map (fun k => if k ≤ 2 then 1 else 0)).sum = 0 := by omega\n  obtain ⟨hh, he⟩ := auxiliary l hz hb\n  exact ⟨hh, by omega⟩"
#print axioms localSevenMoment
#print axioms sevenIntersectionHistogram
trace_use sevenIntersectionHistogram localSevenMoment
