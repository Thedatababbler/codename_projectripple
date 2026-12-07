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
#print axioms FiveValid
run_cmd do
  let info ← getConstInfo ``FiveValid
  let prop ← liftTermElabM do Meta.isProp info.type
  logInfo m!"prop FiveValid {prop}"
#print axioms FiveWeight
run_cmd do
  let info ← getConstInfo ``FiveWeight
  let prop ← liftTermElabM do Meta.isProp info.type
  logInfo m!"prop FiveWeight {prop}"
#print axioms fiveIndexCases
run_cmd do
  let info ← getConstInfo ``fiveIndexCases
  let prop ← liftTermElabM do Meta.isProp info.type
  logInfo m!"prop fiveIndexCases {prop}"
#print axioms fiveAvoidsCommonWeight
run_cmd do
  let info ← getConstInfo ``fiveAvoidsCommonWeight
  let prop ← liftTermElabM do Meta.isProp info.type
  logInfo m!"prop fiveAvoidsCommonWeight {prop}"
#print axioms fiveFourBound
run_cmd do
  let info ← getConstInfo ``fiveFourBound
  let prop ← liftTermElabM do Meta.isProp info.type
  logInfo m!"prop fiveFourBound {prop}"
trace_use fiveIndexCases Facts.result
trace_use fiveAvoidsCommonWeight Facts.result
trace_use fiveFourBound Facts.result
