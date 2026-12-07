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

checked_def FiveOK "(Fin 5 → Row) → Prop" "fun f => ∀ i j k : Fin 5, i ≠ j → i ≠ k → j ≠ k → avoids (f i) (f j) (f k)"
checked_def FiveWeight "(Fin 5 → Row) → Nat" "fun f => (f 0).weight + (f 1).weight + (f 2).weight + (f 3).weight + (f 4).weight"
checked_prop fiveQuadBound "∀ (f : Fin 5 → Row), FiveOK f → ∀ i j k l : Fin 5, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l → (f i).weight + (f j).weight + (f k).weight + (f l).weight ≤ 13" "by\n  intro f h i j k l hij hik hil hjk hjl hkl\n  exact Facts.result.1 (⟨f i, f j, f k, f l⟩ : Board) ⟨h j k l hjk hjl hkl, h i k l hik hil hkl, h i j l hij hil hjl, h i j k hij hik hjk⟩"
checked_prop fiveIndexCases "∀ i : Fin 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4" "by\n  intro i\n  have hb := i.isLt\n  have h : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 := by omega\n  rcases h with h | h | h | h | h\n  · exact Or.inl (Fin.ext h)\n  · exact Or.inr (Or.inl (Fin.ext h))\n  · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))\n  · exact Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h))))\n  · exact Or.inr (Or.inr (Or.inr (Or.inr (Fin.ext h))))"
checked_def FiveCandidate "Fin 5 → Row" "fun i => match i.val with\n  | 0 => ⟨true, true, true, true⟩\n  | 1 => ⟨false, true, true, true⟩\n  | 2 => ⟨true, false, true, true⟩\n  | 3 => ⟨true, true, false, true⟩\n  | _ => ⟨true, true, true, false⟩"
checked_prop fiveHighClass "∀ r : Row, 3 ≤ r.weight → ∃ i : Fin 5, r = FiveCandidate i" "by\n  rintro ⟨x,y,z,w⟩ hw\n  cases x <;> cases y <;> cases z <;> cases w <;>\n    first\n    | exact ⟨0, rfl⟩\n    | exact ⟨1, rfl⟩\n    | exact ⟨2, rfl⟩\n    | exact ⟨3, rfl⟩\n    | exact ⟨4, rfl⟩\n    | simp [Row.weight] at hw <;> omega"
checked_prop fiveHasTriple "∀ r : Row, 3 ≤ r.weight → hasTriple r = true" "by\n  rintro ⟨x,y,z,w⟩ hw\n  cases x <;> cases y <;> cases z <;> cases w <;>\n    first | rfl | (simp [Row.weight] at hw <;> omega)"
checked_prop fiveRepeatImpossible "∀ a b : Row, 3 ≤ a.weight → 3 ≤ b.weight → (a = FiveCandidate 0 ∨ b = FiveCandidate 0) → ¬ avoids a a b" "by\n  intro a b ha hb hf h\n  rcases hf with hfull | hfull\n  · subst a\n    have hc : common (FiveCandidate 0) (FiveCandidate 0) b = b := by\n      rcases b with ⟨x,y,z,w⟩\n      cases x <;> cases y <;> cases z <;> cases w <;> rfl\n    simp [avoids, hc, fiveHasTriple b hb] at h\n  · subst b\n    have hc : common a a (FiveCandidate 0) = a := by\n      rcases a with ⟨x,y,z,w⟩\n      cases x <;> cases y <;> cases z <;> cases w <;> rfl\n    simp [avoids, hc, fiveHasTriple a ha] at h"
#print axioms FiveOK
run_cmd do
  let info ← getConstInfo ``FiveOK
  let prop ← liftTermElabM do Meta.isProp info.type
  logInfo m!"prop FiveOK {prop}"
trace_use FiveOK Mail.rows
#print axioms FiveWeight
run_cmd do
  let info ← getConstInfo ``FiveWeight
  let prop ← liftTermElabM do Meta.isProp info.type
  logInfo m!"prop FiveWeight {prop}"
trace_use FiveWeight Mail.rows
#print axioms fiveQuadBound
run_cmd do
  let info ← getConstInfo ``fiveQuadBound
  let prop ← liftTermElabM do Meta.isProp info.type
  logInfo m!"prop fiveQuadBound {prop}"
trace_use fiveQuadBound Mail.rows
#print axioms fiveIndexCases
run_cmd do
  let info ← getConstInfo ``fiveIndexCases
  let prop ← liftTermElabM do Meta.isProp info.type
  logInfo m!"prop fiveIndexCases {prop}"
trace_use fiveIndexCases Mail.rows
#print axioms FiveCandidate
run_cmd do
  let info ← getConstInfo ``FiveCandidate
  let prop ← liftTermElabM do Meta.isProp info.type
  logInfo m!"prop FiveCandidate {prop}"
trace_use FiveCandidate Mail.rows
#print axioms fiveHighClass
run_cmd do
  let info ← getConstInfo ``fiveHighClass
  let prop ← liftTermElabM do Meta.isProp info.type
  logInfo m!"prop fiveHighClass {prop}"
trace_use fiveHighClass Mail.rows
#print axioms fiveHasTriple
run_cmd do
  let info ← getConstInfo ``fiveHasTriple
  let prop ← liftTermElabM do Meta.isProp info.type
  logInfo m!"prop fiveHasTriple {prop}"
trace_use fiveHasTriple Mail.rows
#print axioms fiveRepeatImpossible
run_cmd do
  let info ← getConstInfo ``fiveRepeatImpossible
  let prop ← liftTermElabM do Meta.isProp info.type
  logInfo m!"prop fiveRepeatImpossible {prop}"
trace_use fiveRepeatImpossible Mail.rows
