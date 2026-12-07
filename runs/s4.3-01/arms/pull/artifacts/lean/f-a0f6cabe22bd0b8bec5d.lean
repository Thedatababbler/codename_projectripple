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

checked_prop sevenSupportLine "∀ l : List Nat, l.length = 22 → l.sum = 70 → (∀ k ∈ l, k ≤ 4) → (l.map (fun k => if k = 4 then 4 else if k = 3 then 1 else 0)).sum ≤ 35 → ((∀ k ∈ l, k = 3 ∨ k = 4) ∧ (l.map (fun k => if k = 4 then 4 else if k = 3 then 1 else 0)).sum = 34)" "by\n  let t : Nat → Nat := fun k => if k = 4 then 4 else if k = 3 then 1 else 0\n  have aux : ∀ l : List Nat, (∀ k ∈ l, k ≤ 4) → ((∀ k ∈ l, k = 3 ∨ k = 4) ∧ 3 * l.sum = 8 * l.length + (l.map t).sum) ∨ 3 * l.sum + 2 ≤ 8 * l.length + (l.map t).sum := by\n    intro l\n    induction l with\n    | nil => exact Or.inl ⟨by simp, by simp⟩\n    | cons k l ih =>\n      intro h\n      have hk := h k (by simp)\n      have hl := ih (fun j hj => h j (by simp [hj]))\n      have step : 3*k = 8+t k ∧ (k=3 ∨ k=4) ∨ 3*k+2 ≤ 8+t k := by\n        have e : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 := by omega\n        rcases e with e|e|e|e|e <;> subst k <;> decide\n      simp only [List.sum_cons, List.length_cons, List.map_cons]\n      rcases hl with ⟨hgood,heq⟩ | hbad <;> rcases step with ⟨hkeq,hkgood⟩ | hkbad\n      · left\n        constructor\n        · intro j hj\n          rcases List.mem_cons.mp hj with rfl | hj\n          · exact hkgood\n          · exact hgood j hj\n        · omega\n      · right; omega\n      · right; omega\n      · right; omega\n  intro l hn hs hk ht\n  change (l.map t).sum ≤ 35 at ht\n  change (∀ k ∈ l, k = 3 ∨ k = 4) ∧ (l.map t).sum = 34\n  rcases aux l hk with ⟨h,he⟩ | he\n  · exact ⟨h, by omega⟩\n  · omega"
#print axioms sevenSupportLine
