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

checked_prop frontierTripleIncidenceSwap "∀ (m ts : List Nat), (m.map (fun c => ts.countP (fun t => covers t c))).sum = (ts.map (fun t => m.countP (fun c => covers t c))).sum" "by\n  have step : ∀ (m ts : List Nat) (c : Nat),\n      (ts.map (fun t => (c :: m).countP (fun d => covers t d))).sum =\n        (ts.map (fun t => m.countP (fun d => covers t d))).sum + ts.countP (fun t => covers t c) := by\n    intro m ts c\n    induction ts with\n    | nil => simp\n    | cons t ts ih =>\n      simp only [List.map_cons, List.sum_cons, List.countP_cons (a := t), ih]\n      rw [List.countP_cons (a := c)]\n      omega\n  intro m ts\n  induction m with\n  | nil =>\n    simp only [List.map_nil, List.sum_nil, List.countP_nil]\n    induction ts with\n    | nil => rfl\n    | cons t ts ih => simpa only [List.map_cons, List.sum_cons, Nat.zero_add] using ih\n  | cons c m ih =>\n    rw [List.map_cons, List.sum_cons, step, ih, Nat.add_comm]"
#print axioms frontierTripleIncidenceSwap
