import Lean
import Ripple.S0.Snapshot

open Lean Elab Command

/-- Both arguments must parse fully as single terms. The host chooses the declaration name. -/
elab "submit_proof " id:ident typeText:str bodyText:str : command => do
  let parseTerm (s : String) : CommandElabM (TSyntax `term) := do
    match Parser.runParserCategory (← getEnv) `term s with
    | .ok stx => pure ⟨stx⟩
    | .error msg => throwError "{msg}"
  let ty ← parseTerm typeText.getString
  let body ← parseTerm bodyText.getString
  elabCommand (← `(theorem $id : $ty := $body))

/-- Recognize a square upper bound submitted under a model-chosen intermediate lemma name. -/
elab "inspect_bound " decl:ident k:num upperName:ident exactName:ident : command => do
  let upper ← `(∀ m : S0.Board, m.valid → m.weight ≤ $k)
  let maxType ← `(S0.MaxWeight $k)
  let (isUpper, isMax) ← liftTermElabM do
    let info ← getConstInfo (← resolveGlobalConstNoOverload decl)
    let u ← Term.elabType upper
    let e ← Term.elabType maxType
    return (← Meta.isDefEq info.type u, ← Meta.isDefEq info.type e)
  if isUpper || isMax then
    let body ← if isMax then `(($decl).1) else `($decl)
    elabCommand (← `(theorem $upperName : $upper := $body))
    elabCommand (← `(#print axioms $upperName))
    if k.getNat == 13 then
      elabCommand (← `(theorem $exactName : S0.MaxWeight 13 :=
        ⟨$upperName, ⟨S0.witness, S0.witnessValid⟩⟩))
      elabCommand (← `(#print axioms $exactName))

/-- Inspect the terms of B's own declarations up to an imported fact. -/
elab "uses_fact " decl:ident fact:ident : command => do
  let env ← getEnv
  let target ← resolveGlobalConstNoOverload fact
  let mut pending := [← resolveGlobalConstNoOverload decl]
  let mut seen : NameSet := {}
  while !pending.isEmpty do
    let name := pending.head!
    pending := pending.tail!
    if name == target then
      logInfo "uses_fact=true"
      return
    if !seen.contains name && (env.getModuleIdxFor? name).isNone then
      seen := seen.insert name
      if let some info := env.find? name then
        pending := info.getUsedConstantsAsSet.toList ++ pending
  logInfo "uses_fact=false"
