module
public meta import Lean
public import Ripple.S0.Snapshot
public import Facts
open S0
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

checked_def entryFive "Row → Fin 4 → Bool" "fun r => ![r.x, r.y, r.z, r.w]"
checked_def zeroFive "Row → Fin 4 → Nat" "fun r j => if entryFive r j = true then 0 else 1"
checked_def outsideFive "Row → Fin 4 → Nat" "fun r k => ∑ j ∈ (Finset.univ : Finset (Fin 4)).erase k, zeroFive r j"
checked_def hitFive "Nat → Nat" "fun n => if n = 0 then 0 else 1"
checked_def validFive "(Fin 5 → Row) → Prop" "fun m => ∀ a b c : Fin 5, a ≠ b → a ≠ c → b ≠ c → avoids (m a) (m b) (m c)"
checked_prop outsideFive_eq_zero "∀ (r : Row) (k : Fin 4), outsideFive r k = 0 ↔ ∀ j : Fin 4, j ≠ k → entryFive r j = true" "by\n  intro r k\n  have hz (j : Fin 4) : zeroFive r j = 0 ↔ entryFive r j = true := by\n    by_cases h : entryFive r j = true <;> simp [zeroFive, h]\n  constructor\n  · intro h j hj\n    have hm : j ∈ (Finset.univ : Finset (Fin 4)).erase k := by simp [hj]\n    have hl : zeroFive r j ≤ outsideFive r k :=\n      Finset.single_le_sum (f := zeroFive r) (fun _ _ => Nat.zero_le _) hm\n    exact (hz j).mp (by omega)\n  · intro h\n    unfold outsideFive\n    apply Finset.sum_eq_zero\n    intro j hj\n    exact (hz j).mpr (h j (Finset.mem_erase.mp hj).1)"
checked_prop hasTriple_five_columns "∀ r : Row, hasTriple r = false ↔ ∀ k : Fin 4, ¬ (∀ j : Fin 4, j ≠ k → entryFive r j = true)" "by\n  rintro ⟨x,y,z,w⟩\n  cases x <;> cases y <;> cases z <;> cases w <;> decide"
checked_prop entryFive_common "∀ (a b c : Row) (j : Fin 4), entryFive (common a b c) j = true ↔ (entryFive a j = true ∧ entryFive b j = true ∧ entryFive c j = true)" "by\n  intro a b c j\n  have aux (p q r : Bool) : (p && q && r) = true ↔ (p = true ∧ q = true ∧ r = true) := by\n    cases p <;> cases q <;> cases r <;> decide\n  fin_cases j <;> exact aux _ _ _"
checked_prop avoids_outside_five "∀ a b c : Row, avoids a b c ↔ ∀ k : Fin 4, ¬ (outsideFive a k = 0 ∧ outsideFive b k = 0 ∧ outsideFive c k = 0)" "by\n  intro a b c\n  simp only [avoids, hasTriple_five_columns, outsideFive_eq_zero, entryFive_common, imp_and, forall_and]"
checked_prop sum_five_nat "∀ f : Fin 5 → Nat, (∑ i : Fin 5, f i) = f 0 + f 1 + f 2 + f 3 + f 4" "by\n  intro f\n  simp [Fin.sum_univ_succ] <;> omega"
checked_prop five_hits_lower "∀ f : Fin 5 → Nat, (∀ a b c : Fin 5, a ≠ b → a ≠ c → b ≠ c → ¬ (f a = 0 ∧ f b = 0 ∧ f c = 0)) → 3 ≤ ∑ i : Fin 5, hitFive (f i)" "by\n  intro f h\n  have h012 := h 0 1 2 (by decide) (by decide) (by decide)\n  have h013 := h 0 1 3 (by decide) (by decide) (by decide)\n  have h014 := h 0 1 4 (by decide) (by decide) (by decide)\n  have h023 := h 0 2 3 (by decide) (by decide) (by decide)\n  have h024 := h 0 2 4 (by decide) (by decide) (by decide)\n  have h034 := h 0 3 4 (by decide) (by decide) (by decide)\n  have h123 := h 1 2 3 (by decide) (by decide) (by decide)\n  have h124 := h 1 2 4 (by decide) (by decide) (by decide)\n  have h134 := h 1 3 4 (by decide) (by decide) (by decide)\n  have h234 := h 2 3 4 (by decide) (by decide) (by decide)\n  clear h\n  rw [sum_five_nat]\n  by_cases h0 : f 0 = 0 <;> by_cases h1 : f 1 = 0 <;>\n    by_cases h2 : f 2 = 0 <;> by_cases h3 : f 3 = 0 <;>\n    by_cases h4 : f 4 = 0 <;> simp_all [hitFive]"
checked_prop five_outside_bound "∀ m : Fin 5 → Row, validFive m → ∀ k : Fin 4, 3 ≤ ∑ i : Fin 5, hitFive (outsideFive (m i) k)" "by\n  intro m hm k\n  apply five_hits_lower\n  intro a b c hab hac hbc\n  exact (avoids_outside_five _ _ _).mp (hm a b c hab hac hbc) k"
#print axioms entryFive
#print axioms zeroFive
#print axioms outsideFive
#print axioms hitFive
#print axioms validFive
#print axioms outsideFive_eq_zero
#print axioms hasTriple_five_columns
#print axioms entryFive_common
#print axioms avoids_outside_five
#print axioms sum_five_nat
#print axioms five_hits_lower
#print axioms five_outside_bound
