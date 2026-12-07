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

checked_prop seven_intersections_34 "∀ l : List Nat, l.length = 22 → l.sum = 70 → (∀ k ∈ l, k ≤ 4) → (l.map (fun k => if k = 4 then 4 else if k = 3 then 1 else 0)).sum ≤ 35 → (∀ k ∈ l, k = 3 ∨ k = 4) ∧ (l.map (fun k => if k = 4 then 4 else if k = 3 then 1 else 0)).sum = 34" "by\n  let t : Nat → Nat := fun k => if k = 4 then 4 else if k = 3 then 1 else 0\n  have aux : ∀ l : List Nat, (∀ k ∈ l, k ≤ 4) →\n      3*l.sum ≤ 8*l.length + (l.map t).sum ∧\n      (∀ k ∈ l, k = 3 ∨ k = 4) ∨\n      3*l.sum + 2 ≤ 8*l.length + (l.map t).sum := by\n    intro l\n    induction l with\n    | nil => simp\n    | cons a l ih =>\n      intro h\n      have ha := h a (by simp)\n      have hl : ∀ k ∈ l, k ≤ 4 := fun k hk => h k (List.mem_cons_of_mem a hk)\n      have he : 3*a ≤ 8 + t a := by\n        simp only [t]; split <;> (try split) <;> omega\n      simp only [List.sum_cons,List.length_cons,List.map_cons,List.mem_cons]\n      rcases ih hl with ⟨hb,hgood⟩ | hbad\n      · by_cases hg : a = 3 ∨ a = 4\n        · exact Or.inl ⟨by omega, fun k hk => hk.elim (fun e => e ▸ hg) (hgood k)⟩\n        · have he' : 3*a + 2 ≤ 8 + t a := by\n            simp only [t]; split <;> (try split) <;> omega\n          exact Or.inr (by omega)\n      · exact Or.inr (by omega)\n  have eq : ∀ l : List Nat, (∀ k ∈ l, k = 3 ∨ k = 4) →\n      3*l.sum = 8*l.length + (l.map t).sum := by\n    intro l\n    induction l with\n    | nil => rfl\n    | cons a l ih =>\n      intro h\n      have hl := ih (fun k hk => h k (List.mem_cons_of_mem a hk))\n      have ha : 3*a = 8 + t a := by\n        rcases h a (by simp) with e | e <;> simp [e,t]\n      simp only [List.sum_cons,List.length_cons,List.map_cons]\n      omega\n  intro l hn hs hk ht\n  change (l.map t).sum ≤ 35 at ht\n  change (∀ k ∈ l, k = 3 ∨ k = 4) ∧ (l.map t).sum = 34\n  rcases aux l hk with ⟨_,hg⟩ | hb\n  · have he := eq l hg\n    exact ⟨hg, by omega⟩\n  · omega"
#print axioms seven_intersections_34
