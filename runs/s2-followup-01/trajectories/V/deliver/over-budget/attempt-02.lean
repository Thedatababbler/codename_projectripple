module
public meta import Lean
public import Ripple.S0.Snapshot
public import Facts
public import Mail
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

checked_def f54Valid "(Fin 5 → Row) → Prop" "fun m => ∀ i j k : Fin 5, i ≠ j → i ≠ k → j ≠ k → avoids (m i) (m j) (m k)"
checked_def f54Weight "(Fin 5 → Row) → Nat" "fun m => (m 0).weight + (m 1).weight + (m 2).weight + (m 3).weight + (m 4).weight"
checked_def f54Candidate "Fin 5 → Row" "fun i => if i = 0 then ⟨true, true, true, true⟩ else if i = 1 then ⟨false, true, true, true⟩ else if i = 2 then ⟨true, false, true, true⟩ else if i = 3 then ⟨true, true, false, true⟩ else ⟨true, true, true, false⟩"
checked_prop f54Cases "∀ i : Fin 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4" "by\n  intro i\n  have hi := i.isLt\n  have h : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 := by omega\n  rcases h with h | h | h | h | h\n  · exact Or.inl (Fin.ext h)\n  · exact Or.inr (Or.inl (Fin.ext h))\n  · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))\n  · exact Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h))))\n  · exact Or.inr (Or.inr (Or.inr (Or.inr (Fin.ext h))))"
checked_prop f54CandidateValid "f54Valid f54Candidate" "by\n  intro i j k\n  rcases f54Cases i with hi | hi | hi | hi | hi <;> subst i <;>\n    rcases f54Cases j with hj | hj | hj | hj | hj <;> subst j <;>\n    rcases f54Cases k with hk | hk | hk | hk | hk <;> subst k <;>\n    unfold avoids <;> decide"
checked_prop f54CandidateWeight "∀ i, (f54Candidate i).weight = if i = 0 then 4 else 3" "by\n  intro i\n  rcases f54Cases i with h | h | h | h | h <;> subst i <;> decide"
checked_prop f54Cover "∀ r : Row, 3 ≤ r.weight → ∃ i, r = f54Candidate i" "by\n  rintro ⟨x,y,z,w⟩\n  cases x <;> cases y <;> cases z <;> cases w <;> intro h <;>\n    first\n    | exact ⟨0, rfl⟩\n    | exact ⟨1, rfl⟩\n    | exact ⟨2, rfl⟩\n    | exact ⟨3, rfl⟩\n    | exact ⟨4, rfl⟩\n    | exfalso; revert h; decide"
checked_prop f54RowCap "∀ r : Row, r.weight ≤ 4" "by\n  rintro ⟨x,y,z,w⟩\n  cases x <;> cases y <;> cases z <;> cases w <;> decide"
checked_prop f54Repeat "∀ r s : Row, 3 ≤ r.weight → s.weight = 4 → ¬ avoids r r s" "by\n  rintro ⟨x,y,z,w⟩ ⟨a,b,c,d⟩\n  cases x <;> cases y <;> cases z <;> cases w <;>\n    cases a <;> cases b <;> cases c <;> cases d <;> unfold avoids <;> decide"
checked_prop f54SingleFour "∀ (m : Fin 5 → Row) (k : Fin 5), (∀ i, (m i).weight = if i = k then 4 else 3) → f54Weight m = 16" "by\n  intro m k h\n  unfold f54Weight\n  rw [h 0, h 1, h 2, h 3, h 4]\n  rcases f54Cases k with e | e | e | e | e <;> subst k <;> decide"
checked_prop f54Rigidity "∀ m : Fin 5 → Row, (f54Valid m ∧ f54Weight m = 16) ↔ ∃ e : Equiv (Fin 5) (Fin 5), ∀ i, m i = f54Candidate (e i)" "by\n  classical\n  intro m\n  constructor\n  · rintro ⟨hv, hw⟩\n    unfold f54Weight at hw\n    have ht (i j k : Fin 5) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : (m i).weight + (m j).weight + (m k).weight ≤ 10 :=\n      (Mail.rows (m i) (m j) (m k)).1 (hv i j k hij hik hjk)\n    have t012 := ht 0 1 2 (by decide) (by decide) (by decide)\n    have t013 := ht 0 1 3 (by decide) (by decide) (by decide)\n    have t014 := ht 0 1 4 (by decide) (by decide) (by decide)\n    have t023 := ht 0 2 3 (by decide) (by decide) (by decide)\n    have t024 := ht 0 2 4 (by decide) (by decide) (by decide)\n    have t034 := ht 0 3 4 (by decide) (by decide) (by decide)\n    have t123 := ht 1 2 3 (by decide) (by decide) (by decide)\n    have t124 := ht 1 2 4 (by decide) (by decide) (by decide)\n    have t134 := ht 1 3 4 (by decide) (by decide) (by decide)\n    have t234 := ht 2 3 4 (by decide) (by decide) (by decide)\n    have hge (i : Fin 5) : 3 ≤ (m i).weight := by\n      rcases f54Cases i with h | h | h | h | h <;> subst i <;> omega\n    have full : ∃ k : Fin 5, (m k).weight = 4 := by\n      by_cases h0 : (m 0).weight = 4\n      · exact ⟨0, h0⟩\n      by_cases h1 : (m 1).weight = 4\n      · exact ⟨1, h1⟩\n      by_cases h2 : (m 2).weight = 4\n      · exact ⟨2, h2⟩\n      by_cases h3 : (m 3).weight = 4\n      · exact ⟨3, h3⟩\n      have c0 := f54RowCap (m 0)\n      have c1 := f54RowCap (m 1)\n      have c2 := f54RowCap (m 2)\n      have c3 := f54RowCap (m 3)\n      have c4 := f54RowCap (m 4)\n      exact ⟨4, by omega⟩\n    have hm : Function.Injective m := by\n      intro i j he\n      by_cases hij : i = j\n      · exact hij\n      exfalso\n      have hi : (m i).weight ≠ 4 := by\n        intro h4\n        have hj4 : (m j).weight = 4 := by rw [← he, h4]\n        have third : ∃ k : Fin 5, i ≠ k ∧ j ≠ k := by\n          by_cases hi0 : i = 0\n          · by_cases hj1 : j = 1\n            · exact ⟨2, hi0 ▸ (by decide : (0 : Fin 5) ≠ 2), hj1 ▸ (by decide : (1 : Fin 5) ≠ 2)⟩\n            · exact ⟨1, hi0 ▸ (by decide : (0 : Fin 5) ≠ 1), hj1⟩\n          · by_cases hj0 : j = 0\n            · by_cases hi1 : i = 1\n              · exact ⟨2, hi1 ▸ (by decide : (1 : Fin 5) ≠ 2), hj0 ▸ (by decide : (0 : Fin 5) ≠ 2)⟩\n              · exact ⟨1, hi1, hj0 ▸ (by decide : (0 : Fin 5) ≠ 1)⟩\n            · exact ⟨0, hi0, hj0⟩\n        obtain ⟨k, hik, hjk⟩ := third\n        have h := ht i j k hij hik hjk\n        have hk := hge k\n        omega\n      obtain ⟨k, hk⟩ := full\n      have hik : i ≠ k := by intro h; exact hi (h.symm ▸ hk)\n      have hjk : j ≠ k := by intro h; exact hi (he.symm ▸ (h.symm ▸ hk))\n      have h := hv i j k hij hik hjk\n      rw [← he] at h\n      exact f54Repeat (m i) (m k) (hge i) hk h\n    let p : Fin 5 → Fin 5 := fun i => Classical.choose (f54Cover (m i) (hge i))\n    have hp (i : Fin 5) : m i = f54Candidate (p i) := Classical.choose_spec (f54Cover (m i) (hge i))\n    have hpI : Function.Injective p := by\n      intro i j h\n      apply hm\n      rw [hp i, hp j, h]\n    have hpS : Function.Surjective p := by\n      first\n      | exact Finite.surjective_of_injective p hpI\n      | exact Finite.surjective_of_injective hpI\n      | exact (Finite.injective_iff_surjective (f := p)).mp hpI\n      | exact?\n    exact ⟨Equiv.ofBijective p ⟨hpI, hpS⟩, hp⟩\n  · rintro ⟨e, he⟩\n    constructor\n    · intro i j k hij hik hjk\n      rw [he i, he j, he k]\n      exact f54CandidateValid (e i) (e j) (e k) (fun h => hij (e.injective h)) (fun h => hik (e.injective h)) (fun h => hjk (e.injective h))\n    · apply f54SingleFour m (e.symm 0)\n      intro i\n      rw [he i, f54CandidateWeight]\n      have h : e i = 0 ↔ i = e.symm 0 := by\n        constructor\n        · intro hi\n          apply e.injective\n          rw [hi, e.apply_symm_apply]\n        · intro hi\n          rw [hi, e.apply_symm_apply]\n      rw [h]"
checked_prop five_board_rigidity_and_max "(∀ m : Fin 5 → Row, (f54Valid m ∧ f54Weight m = 16) ↔ ∃ e : Equiv (Fin 5) (Fin 5), ∀ i, m i = f54Candidate (e i)) ∧ (∀ m : Fin 5 → Row, f54Valid m → f54Weight m ≤ 16) ∧ (∃ m : Fin 5 → Row, f54Valid m ∧ f54Weight m = 16)" "by\n  constructor\n  · exact f54Rigidity\n  constructor\n  · intro m hv\n    have cut (i j k l : Fin 5) (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) : (m i).weight + (m j).weight + (m k).weight + (m l).weight ≤ 13 :=\n      Facts.result.1 (⟨m i, m j, m k, m l⟩ : Board) ⟨hv j k l hjk hjl hkl, hv i k l hik hil hkl, hv i j l hij hil hjl, hv i j k hij hik hjk⟩\n    have a := cut 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)\n    have b := cut 0 1 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)\n    have c := cut 0 1 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)\n    have d := cut 0 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)\n    have e := cut 1 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)\n    unfold f54Weight\n    omega\n  · exact ⟨f54Candidate, (f54Rigidity f54Candidate).2 ⟨Equiv.refl _, fun _ => rfl⟩⟩"
#print axioms f54Valid
#print axioms f54Weight
#print axioms f54Candidate
#print axioms f54Cases
#print axioms f54CandidateValid
#print axioms f54CandidateWeight
#print axioms f54Cover
#print axioms f54RowCap
#print axioms f54Repeat
#print axioms f54SingleFour
#print axioms f54Rigidity
#print axioms five_board_rigidity_and_max
trace_use five_board_rigidity_and_max Mail.rows
