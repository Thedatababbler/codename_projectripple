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

checked_prop golomb_prefix_amo_projection "∀ (m : Nat) (q : Nat → Prop), (∃ (s : Nat → Prop), (∀ i, i+1 < m → q i → s i) ∧ (∀ i, i+2 < m → s i → s (i+1)) ∧ (∀ i, i+1 < m → q (i+1) → ¬ s i)) ↔ (∀ i j, i < j → j < m → q i → ¬ q j)" "by\n  intro m q\n  constructor\n  · rintro ⟨s, start, step, stop⟩ i j hij hj hi hqj\n    cases j with\n    | zero => omega\n    | succ t =>\n      have aux : ∀ t, i ≤ t → t+1 < m → s t := by\n        intro t\n        induction t with\n        | zero =>\n          intro hle hlt\n          have e : i = 0 := by omega\n          subst i\n          exact start 0 hlt hi\n        | succ t ih =>\n          intro hle hlt\n          by_cases e : i = t+1\n          · subst i\n            exact start (t+1) hlt hi\n          · exact step t (by omega) (ih (by omega) (by omega))\n      exact stop t hj hqj (aux t (by omega) hj)\n  · intro h\n    refine ⟨fun t => ∃ i, i ≤ t ∧ q i, ?_, ?_, ?_⟩\n    · intro i _ hi\n      exact ⟨i, Nat.le_refl _, hi⟩\n    · rintro i _ ⟨j, hj, hq⟩\n      exact ⟨j, by omega, hq⟩\n    · rintro i hi hqi ⟨j, hj, hqj⟩\n      exact h j (i+1) (by omega) hi hqj hqi"
#print axioms golomb_prefix_amo_projection
