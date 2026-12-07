module
public meta import Lean
public import Std
namespace Study
public abbrev Ruler := List Nat
@[expose] public def diffs : List Nat → List Nat
  | [] => []
  | x :: xs => (xs.map (fun y => y-x)) ++ diffs xs
@[expose] public def span (a : Ruler) : Nat := a.getLastD 0
@[expose] public def Golomb (a : Ruler) : Prop := a.head? = some 0 ∧ a.Pairwise (· < ·) ∧ (diffs a).Nodup
@[expose] public def Family (a : Ruler) : Prop := a.length = 29 ∧ Golomb a
end Study
open Study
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

checked_prop golomb_prefix_at_most_one "∀ (m : Nat) (hit pref : Nat → Prop), (¬ pref 0) → (∀ k, k < m → (pref (k+1) ↔ pref k ∨ hit k) ∧ ¬ (pref k ∧ hit k)) → ∀ i j, i < j → j < m → hit i → ¬ hit j" "by\n  intro m hit pref h0 hrec i j hij hj hi hhitj\n  have hi1 : pref (i+1) := (hrec i (by omega)).1.mpr (Or.inr hi)\n  have propagate : ∀ t, i+1 ≤ t → t ≤ j → pref t := by\n    intro t\n    induction t with\n    | zero => intro h; omega\n    | succ t ih =>\n      intro hlo hhi\n      by_cases heq : t+1 = i+1\n      · simpa only [heq] using hi1\n      · exact (hrec t (by omega)).1.mpr (Or.inl (ih (by omega) (by omega)))\n  exact (hrec j hj).2 ⟨propagate j (by omega) (by omega), hhitj⟩"
checked_prop golomb_prefix_encoding_iff "∀ (m : Nat) (hit : Nat → Prop), (∃ pref : Nat → Prop, (¬ pref 0) ∧ (∀ k, k < m → (pref (k+1) ↔ pref k ∨ hit k) ∧ ¬ (pref k ∧ hit k))) ↔ (∀ i j, i < j → j < m → hit i → ¬ hit j)" "by\n  intro m hit\n  constructor\n  · rintro ⟨pref, h0, hs⟩\n    exact golomb_prefix_at_most_one m hit pref h0 hs\n  · intro h\n    refine ⟨fun k => ∃ i, i < k ∧ hit i, ?_, ?_⟩\n    · rintro ⟨i, hi, _⟩\n      omega\n    · intro k hk\n      constructor\n      · constructor\n        · rintro ⟨i, hi, hhit⟩\n          by_cases hik : i < k\n          · exact Or.inl ⟨i, hik, hhit⟩\n          · have he : i = k := by omega\n            exact Or.inr (he ▸ hhit)\n        · rintro (⟨i, hi, hhit⟩ | hh)\n          · exact ⟨i, by omega, hhit⟩\n          · exact ⟨k, by omega, hh⟩\n      · rintro ⟨⟨i, hi, hh⟩, hkHit⟩\n        exact h i k hi hk hh hkHit"
#print axioms golomb_prefix_at_most_one
#print axioms golomb_prefix_encoding_iff
trace_use golomb_prefix_encoding_iff golomb_prefix_at_most_one
