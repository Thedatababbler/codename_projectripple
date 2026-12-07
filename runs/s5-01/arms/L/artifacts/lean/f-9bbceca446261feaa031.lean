module
public meta import Lean
public import Frontier
public import Seed
open Frontier Baseline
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

checked_prop frontierCoversIntersectionProbe "∀ t a b : Nat, covers t (a &&& b) = (covers t a && covers t b)" "by\n  intro t a b\n  unfold covers\n  simp only [Bool.and_eq_true, beq_iff_eq_true]\n  apply Bool.eq_iff_iff.mpr\n  simp only [Bool.and_eq_true, beq_iff_eq]\n  constructor\n  · intro h\n    constructor\n    · calc\n        t &&& a = (t &&& (a &&& b)) &&& a := congrArg (fun x => x &&& a) h.symm\n        _ = t &&& (a &&& b) := by simp [Nat.and_assoc, Nat.and_comm, Nat.and_left_comm]\n        _ = t := h\n    · calc\n        t &&& b = (t &&& (a &&& b)) &&& b := congrArg (fun x => x &&& b) h.symm\n        _ = t &&& (a &&& b) := by simp [Nat.and_assoc, Nat.and_comm, Nat.and_left_comm]\n        _ = t := h\n  · rintro ⟨ha,hb⟩\n    rw [← Nat.and_assoc, ha, hb]"
#print axioms frontierCoversIntersectionProbe
