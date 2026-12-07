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

checked_def fiveValid "(Fin 5 → Row) → Prop" "fun m => ∀ i j k : Fin 5, i ≠ j → i ≠ k → j ≠ k → avoids (m i) (m j) (m k)"
checked_def fiveWeight "(Fin 5 → Row) → Nat" "fun m => (m 0).weight + (m 1).weight + (m 2).weight + (m 3).weight + (m 4).weight"
checked_def fiveCandidate "Fin 5 → Row" "fun i => if i = 0 then ⟨true, true, true, true⟩ else if i = 1 then ⟨false, true, true, true⟩ else if i = 2 then ⟨true, false, true, true⟩ else if i = 3 then ⟨true, true, false, true⟩ else ⟨true, true, true, false⟩"
checked_prop fiveRowCap "∀ r : Row, r.weight ≤ 4" "by\n  rintro ⟨x, y, z, w⟩\n  cases x <;> cases y <;> cases z <;> cases w <;> decide"
checked_prop fiveDuplicateLimits "∀ a b : Row, avoids a a b → 3 ≤ a.weight → 3 ≤ b.weight → a.weight ≤ 3 ∧ b.weight ≤ 3" "by\n  rintro ⟨x, y, z, w⟩ ⟨u, v, s, t⟩\n  unfold avoids\n  cases x <;> cases y <;> cases z <;> cases w <;> cases u <;> cases v <;> cases s <;> cases t <;> decide"
checked_prop fiveCandidateCovers "∀ r : Row, 3 ≤ r.weight → ∃ i : Fin 5, r = fiveCandidate i" "by\n  rintro ⟨x, y, z, w⟩ h\n  cases x <;> cases y <;> cases z <;> cases w <;>\n    first\n    | exact ⟨0, rfl⟩\n    | exact ⟨1, rfl⟩\n    | exact ⟨2, rfl⟩\n    | exact ⟨3, rfl⟩\n    | exact ⟨4, rfl⟩\n    | simp [Row.weight] at h"
checked_prop fiveThird "∀ i j : Fin 5, ∃ k : Fin 5, k ≠ i ∧ k ≠ j" "by decide"
checked_prop five_eq16_perm "∀ m : Fin 5 → Row, fiveValid m → fiveWeight m = 16 → ∃ e : Equiv (Fin 5) (Fin 5), ∀ i, m i = fiveCandidate (e i)" "by\n  classical\n  intro m hv hw\n  change (m 0).weight + (m 1).weight + (m 2).weight + (m 3).weight + (m 4).weight = 16 at hw\n  have ht (i j k : Fin 5) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : (m i).weight + (m j).weight + (m k).weight ≤ 10 :=\n    (Mail.rows (m i) (m j) (m k)).1 (hv i j k hij hik hjk)\n  have t012 := ht 0 1 2 (by decide) (by decide) (by decide)\n  have t013 := ht 0 1 3 (by decide) (by decide) (by decide)\n  have t014 := ht 0 1 4 (by decide) (by decide) (by decide)\n  have t023 := ht 0 2 3 (by decide) (by decide) (by decide)\n  have t024 := ht 0 2 4 (by decide) (by decide) (by decide)\n  have t034 := ht 0 3 4 (by decide) (by decide) (by decide)\n  have t123 := ht 1 2 3 (by decide) (by decide) (by decide)\n  have t124 := ht 1 2 4 (by decide) (by decide) (by decide)\n  have t134 := ht 1 3 4 (by decide) (by decide) (by decide)\n  have t234 := ht 2 3 4 (by decide) (by decide) (by decide)\n  have c0 := fiveRowCap (m 0)\n  have c1 := fiveRowCap (m 1)\n  have c2 := fiveRowCap (m 2)\n  have c3 := fiveRowCap (m 3)\n  have c4 := fiveRowCap (m 4)\n  have hge : ∀ i : Fin 5, 3 ≤ (m i).weight := by\n    intro i\n    fin_cases i <;> omega\n  have hfull : ∃ i : Fin 5, (m i).weight = 4 := by\n    by_contra h\n    have hn (i : Fin 5) : (m i).weight ≠ 4 := fun hi => h ⟨i, hi⟩\n    have n0 := hn 0\n    have n1 := hn 1\n    have n2 := hn 2\n    have n3 := hn 3\n    have n4 := hn 4\n    omega\n  have hm : Function.Injective m := by\n    intro i j he\n    by_contra hij\n    obtain ⟨f, hf⟩ := hfull\n    have hl (k : Fin 5) (hki : k ≠ i) (hkj : k ≠ j) :\n        (m i).weight ≤ 3 ∧ (m k).weight ≤ 3 := by\n      have ha := hv i j k hij hki.symm hkj.symm\n      rw [← he] at ha\n      exact fiveDuplicateLimits (m i) (m k) ha (hge i) (hge k)\n    obtain ⟨k, hki, hkj⟩ := fiveThird i j\n    have hi3 := (hl k hki hkj).1\n    by_cases hfi : f = i\n    · rw [hfi] at hf\n      omega\n    by_cases hfj : f = j\n    · rw [hfj, ← he] at hf\n      omega\n    have hf3 := (hl f hfi hfj).2\n    omega\n  choose p hp using fun i : Fin 5 => fiveCandidateCovers (m i) (hge i)\n  have hpI : Function.Injective p := by\n    intro i j hij\n    apply hm\n    rw [hp i, hp j, hij]\n  have hpS : Function.Surjective p := by\n    first\n    | exact Finite.surjective_of_injective p hpI\n    | exact Finite.surjective_of_injective hpI\n    | exact (Finite.injective_iff_surjective (f := p)).mp hpI\n    | exact?\n  exact ⟨Equiv.ofBijective p ⟨hpI, hpS⟩, hp⟩"
#print axioms fiveValid
#print axioms fiveWeight
#print axioms fiveCandidate
#print axioms fiveRowCap
#print axioms fiveDuplicateLimits
#print axioms fiveCandidateCovers
#print axioms fiveThird
#print axioms five_eq16_perm
trace_use five_eq16_perm Mail.rows
