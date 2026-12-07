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

checked_prop boolPrefixExactCount "∀ (m t : Nat) (occ : Nat → Bool), (∃ c : Nat → Nat, c 0 = 0 ∧ (∀ k, k < m → c (k+1) = c k + (if occ k then 1 else 0)) ∧ c m = t) ↔ ((List.range m).map occ).count true = t" "by\n  intro m t occ\n  let C : Nat → Nat := fun k => ((List.range k).map occ).count true\n  have h0 : C 0 = 0 := rfl\n  have hs (k : Nat) : C (k+1) = C k + (if occ k then 1 else 0) := by\n    change ((List.range (k+1)).map occ).count true = ((List.range k).map occ).count true + (if occ k then 1 else 0)\n    rw [List.range_succ, List.map_append, List.count_append]\n    cases h : occ k <;> simp [h]\n  change (∃ c : Nat → Nat, c 0 = 0 ∧ (∀ k, k < m → c (k+1) = c k + (if occ k then 1 else 0)) ∧ c m = t) ↔ C m = t\n  constructor\n  · rintro ⟨c, hc0, hcS, hct⟩\n    have he (k : Nat) : k ≤ m → c k = C k := by\n      induction k with\n      | zero => intro _; exact hc0.trans h0.symm\n      | succ k ih =>\n        intro hk\n        have hlt : k < m := by omega\n        rw [hcS k hlt, hs k, ih (Nat.le_of_lt hlt)]\n    exact (he m (Nat.le_refl m)).symm.trans hct\n  · intro ht\n    exact ⟨C, h0, fun k _ => hs k, ht⟩"
#print axioms boolPrefixExactCount
