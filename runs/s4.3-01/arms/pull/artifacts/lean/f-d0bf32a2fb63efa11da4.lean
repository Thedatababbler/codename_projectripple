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

checked_prop seven_support_line_checked "∀ (xs : List Nat), (∀ k ∈ xs, k ≤ 4) → xs.length = 22 → xs.sum = 70 → (xs.map (fun k => if k = 4 then 4 else if k = 3 then 1 else 0)).sum ≤ 35 → ∀ k ∈ xs, 3 ≤ k" "by\n  let t : Nat → Nat := fun k => if k = 4 then 4 else if k = 3 then 1 else 0\n  have line (k : Nat) (hk : k ≤ 4) : 3*k ≤ 8 + t k := by\n    simp only [t]; split <;> try split <;> omega\n  have strong (k : Nat) (hk : k < 3) : 3*k + 2 ≤ 8 + t k := by\n    simp only [t]; split <;> try split <;> omega\n  have all (ys : List Nat) (hy : ∀ k ∈ ys, k ≤ 4) : 3*ys.sum ≤ 8*ys.length + (ys.map t).sum := by\n    induction ys with\n    | nil => simp\n    | cons a ys ih =>\n      have ha := line a (hy a (by simp))\n      have ht := ih (fun k h => hy k (by simp [h]))\n      simp only [List.sum_cons, List.length_cons, List.map_cons]\n      omega\n  have bad (ys : List Nat) (hy : ∀ k ∈ ys, k ≤ 4) (hbad : ∃ k ∈ ys, k < 3) : 3*ys.sum + 2 ≤ 8*ys.length + (ys.map t).sum := by\n    induction ys with\n    | nil => simp at hbad\n    | cons a ys ih =>\n      have htail : ∀ k ∈ ys, k ≤ 4 := fun k h => hy k (by simp [h])\n      simp only [List.sum_cons, List.length_cons, List.map_cons]\n      by_cases ha : a < 3\n      · have h₁ := strong a ha\n        have h₂ := all ys htail\n        omega\n      · have h₁ := line a (hy a (by simp))\n        have hb : ∃ k ∈ ys, k < 3 := by\n          obtain ⟨k, hm, hk⟩ := hbad\n          rcases List.mem_cons.mp hm with h | h\n          · subst k; exact False.elim (ha hk)\n          · exact ⟨k, h, hk⟩\n        have h₂ := ih htail hb\n        omega\n  intro xs hx hl hs ht k hk\n  change (xs.map t).sum ≤ 35 at ht\n  by_contra h\n  have hlt : k < 3 := by omega\n  have hh := bad xs hx ⟨k, hk, hlt⟩\n  omega"
#print axioms seven_support_line_checked
