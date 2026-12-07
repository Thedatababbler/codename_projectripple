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

checked_def FiveValid "(Fin 5 → Row) → Prop" "fun m => ∀ i j k : Fin 5, i ≠ j → i ≠ k → j ≠ k → avoids (m i) (m j) (m k)"
checked_def FiveWeight "(Fin 5 → Row) → Nat" "fun m => (m 0).weight + (m 1).weight + (m 2).weight + (m 3).weight + (m 4).weight"
checked_prop fiveIndexCases "∀ i : Fin 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4" "by\n  intro i\n  have hi : i.val < 5 := i.isLt\n  have h : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 := by omega\n  rcases h with h | h | h | h | h\n  · exact Or.inl (Fin.ext h)\n  · exact Or.inr (Or.inl (Fin.ext h))\n  · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))\n  · exact Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h))))\n  · exact Or.inr (Or.inr (Or.inr (Or.inr (Fin.ext h))))"
checked_prop fiveAvoidsCommonWeight "∀ a b c : Row, avoids a b c ↔ (common a b c).weight ≤ 2" "by\n  have h : ∀ r : Row, hasTriple r = false ↔ r.weight ≤ 2 := by\n    intro r\n    rcases r with ⟨x,y,z,w⟩\n    cases x <;> cases y <;> cases z <;> cases w <;> decide\n  intro a b c\n  exact h (common a b c)"
checked_prop fiveFourBound "∀ (m : Fin 5 → Row), FiveValid m → ∀ i j k l : Fin 5, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l → (m i).weight + (m j).weight + (m k).weight + (m l).weight ≤ 13" "by\n  intro m hv i j k l hij hik hil hjk hjl hkl\n  have hm : Board.valid ⟨m i, m j, m k, m l⟩ := ⟨hv j k l hjk hjl hkl, hv i k l hik hil hkl, hv i j l hij hil hjl, hv i j k hij hik hjk⟩\n  exact Facts.result.1 _ hm"
checked_prop fiveDeletionBounds "∀ m : Fin 5 → Row, FiveValid m → FiveWeight m ≤ 16 ∧ (FiveWeight m = 16 → ∀ i, 3 ≤ (m i).weight)" "by\n  intro m hv\n  have h0 := fiveFourBound m hv 1 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)\n  have h1 := fiveFourBound m hv 0 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)\n  have h2 := fiveFourBound m hv 0 1 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)\n  have h3 := fiveFourBound m hv 0 1 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)\n  have h4 := fiveFourBound m hv 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)\n  unfold FiveWeight\n  constructor\n  · omega\n  · intro hw i\n    rcases fiveIndexCases i with rfl | rfl | rfl | rfl | rfl <;> omega"
checked_def fiveFull "Row" "⟨true, true, true, true⟩"
checked_def fiveCandidate "Fin 5 → Row" "![fiveFull, ⟨false, true, true, true⟩, ⟨true, false, true, true⟩, ⟨true, true, false, true⟩, ⟨true, true, true, false⟩]"
checked_prop fiveWeightSum "∀ m : Fin 5 → Row, FiveWeight m = ∑ i : Fin 5, (m i).weight" "by\n  intro m\n  simp [FiveWeight, Fin.sum_univ_succ, Nat.add_assoc]"
checked_prop fiveCandidateCertified "FiveValid fiveCandidate ∧ FiveWeight fiveCandidate = 16" "by\n  constructor\n  · unfold FiveValid avoids\n    decide\n  · rw [fiveWeightSum]\n    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]\n    decide"
checked_prop fiveNonfullBound "∀ r : Row, r ≠ fiveFull → r.weight ≤ 3" "by\n  rintro ⟨x,y,z,w⟩\n  cases x <;> cases y <;> cases z <;> cases w <;> (intro h; first | (exact False.elim (h rfl)) | decide)"
checked_prop fiveHeavyCandidate "∀ r : Row, 3 ≤ r.weight → ∃ i : Fin 5, fiveCandidate i = r" "by\n  rintro ⟨x,y,z,w⟩\n  cases x <;> cases y <;> cases z <;> cases w <;> (intro h; first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩ | exact ⟨4, rfl⟩ | exact False.elim ((by decide : ¬ (3 ≤ Row.weight _)) h))"
checked_prop fiveThirdIndex "∀ i j : Fin 5, ∃ k : Fin 5, i ≠ k ∧ j ≠ k" "by\n  intro i j\n  fin_cases i <;> fin_cases j <;> decide"
checked_prop fiveCommonFullPair "∀ r : Row, common fiveFull fiveFull r = r" "by\n  rintro ⟨x,y,z,w⟩\n  cases x <;> cases y <;> cases z <;> cases w <;> rfl"
checked_prop fiveCommonRepeat "∀ r : Row, common r r fiveFull = r" "by\n  rintro ⟨x,y,z,w⟩\n  cases x <;> cases y <;> cases z <;> cases w <;> rfl"
checked_prop fiveEqualityRigid "∀ m : Fin 5 → Row, (FiveValid m ∧ FiveWeight m = 16) ↔ ∃ e : Fin 5 ≃ Fin 5, m = fun i => fiveCandidate (e i)" "by\n  intro m\n  constructor\n  · rintro ⟨hv, hw⟩\n    have hlo := (fiveDeletionBounds m hv).2 hw\n    have hex : ∃ t : Fin 5, m t = fiveFull := by\n      by_contra! hn\n      have h0 := fiveNonfullBound (m 0) (hn 0)\n      have h1 := fiveNonfullBound (m 1) (hn 1)\n      have h2 := fiveNonfullBound (m 2) (hn 2)\n      have h3 := fiveNonfullBound (m 3) (hn 3)\n      have h4 := fiveNonfullBound (m 4) (hn 4)\n      rw [fiveWeightSum] at hw\n      simp [Fin.sum_univ_succ] at hw\n      omega\n    obtain ⟨t, ht⟩ := hex\n    have hm : Function.Injective m := by\n      intro i j he\n      by_contra hij\n      by_cases hi : m i = fiveFull\n      · obtain ⟨k, hik, hjk⟩ := fiveThirdIndex i j\n        have hc := (fiveAvoidsCommonWeight _ _ _).mp (hv i j k hij hik hjk)\n        rw [← he, hi, fiveCommonFullPair] at hc\n        have hk := hlo k\n        omega\n      · have hit : i ≠ t := fun h => hi (h.symm ▸ ht)\n        have hjt : j ≠ t := fun h => hi (he.trans (h.symm ▸ ht))\n        have hc := (fiveAvoidsCommonWeight _ _ _).mp (hv i j t hij hit hjt)\n        rw [← he, ht, fiveCommonRepeat] at hc\n        have hk := hlo i\n        omega\n    let f : Fin 5 → Fin 5 := fun i => Classical.choose (fiveHeavyCandidate (m i) (hlo i))\n    have hf (i : Fin 5) : fiveCandidate (f i) = m i := Classical.choose_spec (fiveHeavyCandidate (m i) (hlo i))\n    have hfi : Function.Injective f := by\n      intro i j h\n      apply hm\n      rw [← hf i, ← hf j, h]\n    let e := Equiv.ofBijective f ⟨hfi, Finite.injective_iff_surjective.mp hfi⟩\n    exact ⟨e, funext fun i => (hf i).symm⟩\n  · rintro ⟨e, rfl⟩\n    constructor\n    · intro i j k hij hik hjk\n      exact fiveCandidateCertified.1 (e i) (e j) (e k) (fun h => hij (e.injective h)) (fun h => hik (e.injective h)) (fun h => hjk (e.injective h))\n    · rw [fiveWeightSum, e.sum_comp (fun i => (fiveCandidate i).weight), ← fiveWeightSum]\n      exact fiveCandidateCertified.2"
#print axioms fiveFull
#print axioms fiveCandidate
#print axioms fiveWeightSum
#print axioms fiveCandidateCertified
#print axioms fiveNonfullBound
#print axioms fiveHeavyCandidate
#print axioms fiveThirdIndex
#print axioms fiveCommonFullPair
#print axioms fiveCommonRepeat
#print axioms fiveEqualityRigid
