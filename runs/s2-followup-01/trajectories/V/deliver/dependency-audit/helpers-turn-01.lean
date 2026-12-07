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
#print axioms fiveValid
run_cmd do
  let info ← getConstInfo ``fiveValid
  let prop ← liftTermElabM do Meta.isProp info.type
  logInfo m!"prop fiveValid {prop}"
trace_use fiveValid Mail.rows
#print axioms fiveWeight
run_cmd do
  let info ← getConstInfo ``fiveWeight
  let prop ← liftTermElabM do Meta.isProp info.type
  logInfo m!"prop fiveWeight {prop}"
trace_use fiveWeight Mail.rows
#print axioms fiveCandidate
run_cmd do
  let info ← getConstInfo ``fiveCandidate
  let prop ← liftTermElabM do Meta.isProp info.type
  logInfo m!"prop fiveCandidate {prop}"
trace_use fiveCandidate Mail.rows
#print axioms fiveRowCap
run_cmd do
  let info ← getConstInfo ``fiveRowCap
  let prop ← liftTermElabM do Meta.isProp info.type
  logInfo m!"prop fiveRowCap {prop}"
trace_use fiveRowCap Mail.rows
#print axioms fiveDuplicateLimits
run_cmd do
  let info ← getConstInfo ``fiveDuplicateLimits
  let prop ← liftTermElabM do Meta.isProp info.type
  logInfo m!"prop fiveDuplicateLimits {prop}"
trace_use fiveDuplicateLimits Mail.rows
#print axioms fiveCandidateCovers
run_cmd do
  let info ← getConstInfo ``fiveCandidateCovers
  let prop ← liftTermElabM do Meta.isProp info.type
  logInfo m!"prop fiveCandidateCovers {prop}"
trace_use fiveCandidateCovers Mail.rows
#print axioms fiveThird
run_cmd do
  let info ← getConstInfo ``fiveThird
  let prop ← liftTermElabM do Meta.isProp info.type
  logInfo m!"prop fiveThird {prop}"
trace_use fiveThird Mail.rows
trace_use fiveRowCap Facts.result
trace_use fiveRowCap Mail.rows
trace_use fiveDuplicateLimits Facts.result
trace_use fiveDuplicateLimits Mail.rows
trace_use fiveCandidateCovers Facts.result
trace_use fiveCandidateCovers Mail.rows
trace_use fiveThird Facts.result
trace_use fiveThird Mail.rows
