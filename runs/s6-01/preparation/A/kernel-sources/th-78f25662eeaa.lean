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

checked_prop frontierCoversIntersection "∀ t c d : Nat, covers t (c &&& d) = true ↔ covers t c = true ∧ covers t d = true" "by\n  intro t c d\n  simp only [covers, beq_iff_eq]\n  constructor\n  · intro h\n    constructor\n    · calc\n        c &&& t = c &&& ((c &&& d) &&& t) := congrArg (fun x => c &&& x) h.symm\n        _ = (c &&& (c &&& d)) &&& t := (Nat.and_assoc _ _ _).symm\n        _ = (c &&& d) &&& t := by rw [← Nat.and_assoc, Nat.and_self]\n        _ = t := h\n    · calc\n        d &&& t = d &&& ((c &&& d) &&& t) := congrArg (fun x => d &&& x) h.symm\n        _ = (d &&& (c &&& d)) &&& t := (Nat.and_assoc _ _ _).symm\n        _ = (c &&& d) &&& t := by rw [Nat.and_comm c d, ← Nat.and_assoc, Nat.and_self, Nat.and_comm d c]\n        _ = t := h\n  · rintro ⟨hc, hd⟩\n    rw [Nat.and_assoc, hd, hc]"
#print axioms frontierCoversIntersection
