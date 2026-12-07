open Lean Meta Elab Command

-- Compare the type with the types of imported theorem constants used directly by the proof.
-- Only a positive definitional equality is a suppression witness.
elab "imported_aliases " id:ident : command => do
  let ci ← getConstInfo (← resolveGlobalConstNoOverload id)
  let some val := ci.value? (allowOpaque := true) | throwError "missing proof"
  let env ← getEnv
  let aliases ← liftTermElabM do
    let mut same : Array String := #[]
    let mut pending := val.getUsedConstants.toList
    let mut visited : NameSet := {}
    while !pending.isEmpty do
      let n := pending.head!
      pending := pending.tail!
      if visited.contains n then continue
      visited := visited.insert n
      if (env.getModuleIdxFor? n).isNone then
        if let some localInfo := env.find? n then
          if let some body := localInfo.value? (allowOpaque := true) then
            pending := body.getUsedConstants.toList ++ pending
      if let some info := env.find? n then
        if (env.getModuleIdxFor? n).isSome then
          let e ← mkConstWithFreshMVarLevels n
          let ty ← inferType e
          if ← withoutModifyingState (isDefEq ci.type ty) then
            same := same.push (toString info.name)
    return same
  logInfo m!"IMPORTED_ALIASES {(toJson aliases).compress}"
