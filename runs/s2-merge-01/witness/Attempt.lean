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
#print axioms f54Valid
run_cmd do
  let info ← getConstInfo ``f54Valid
  let b ← liftTermElabM do Meta.isProp info.type
  logInfo m!"prop f54Valid {b}"
#print axioms f54Weight
run_cmd do
  let info ← getConstInfo ``f54Weight
  let b ← liftTermElabM do Meta.isProp info.type
  logInfo m!"prop f54Weight {b}"
#print axioms f54Candidate
run_cmd do
  let info ← getConstInfo ``f54Candidate
  let b ← liftTermElabM do Meta.isProp info.type
  logInfo m!"prop f54Candidate {b}"
#print axioms f54Cases
run_cmd do
  let info ← getConstInfo ``f54Cases
  let b ← liftTermElabM do Meta.isProp info.type
  logInfo m!"prop f54Cases {b}"
#print axioms f54CandidateValid
run_cmd do
  let info ← getConstInfo ``f54CandidateValid
  let b ← liftTermElabM do Meta.isProp info.type
  logInfo m!"prop f54CandidateValid {b}"
#print axioms f54CandidateWeight
run_cmd do
  let info ← getConstInfo ``f54CandidateWeight
  let b ← liftTermElabM do Meta.isProp info.type
  logInfo m!"prop f54CandidateWeight {b}"
#print axioms f54Cover
run_cmd do
  let info ← getConstInfo ``f54Cover
  let b ← liftTermElabM do Meta.isProp info.type
  logInfo m!"prop f54Cover {b}"
#print axioms f54RowCap
run_cmd do
  let info ← getConstInfo ``f54RowCap
  let b ← liftTermElabM do Meta.isProp info.type
  logInfo m!"prop f54RowCap {b}"
#print axioms f54Repeat
run_cmd do
  let info ← getConstInfo ``f54Repeat
  let b ← liftTermElabM do Meta.isProp info.type
  logInfo m!"prop f54Repeat {b}"
#print axioms f54SingleFour
run_cmd do
  let info ← getConstInfo ``f54SingleFour
  let b ← liftTermElabM do Meta.isProp info.type
  logInfo m!"prop f54SingleFour {b}"
trace_use f54Cases Facts.result
trace_use f54Cases Mail.rows
trace_use f54CandidateValid Facts.result
trace_use f54CandidateValid Mail.rows
trace_use f54CandidateWeight Facts.result
trace_use f54CandidateWeight Mail.rows
trace_use f54Cover Facts.result
trace_use f54Cover Mail.rows
trace_use f54RowCap Facts.result
trace_use f54RowCap Mail.rows
trace_use f54Repeat Facts.result
trace_use f54Repeat Mail.rows
trace_use f54SingleFour Facts.result
trace_use f54SingleFour Mail.rows
