
open Lean Meta Elab Command

private meta partial def shapeText (e : Expr) : String :=
  match e with
  | .bvar i => "#" ++ toString i
  | .fvar id => "$" ++ toString id.name
  | .mvar id => "?" ++ toString id.name
  | .sort u => "Sort:" ++ toString u
  | .const n us => toString n ++ ":" ++ toString us
  | .app f x => "(" ++ shapeText f ++ " " ++ shapeText x ++ ")"
  | .lam _ a b _ => "(lam " ++ shapeText a ++ " " ++ shapeText b ++ ")"
  | .forallE _ a b _ => "(pi " ++ shapeText a ++ " " ++ shapeText b ++ ")"
  | .letE _ a v b _ => "(let " ++ shapeText a ++ " " ++ shapeText v ++ " " ++ shapeText b ++ ")"
  | .lit l => reprStr l
  | .mdata _ x => shapeText x
  | .proj n i x => "(proj " ++ toString n ++ " " ++ toString i ++ " " ++ shapeText x ++ ")"

elab "s5_shape " id:ident : command => do
  let ci ← getConstInfo (← resolveGlobalConstNoOverload id)
  let result ← liftTermElabM <| forallTelescope ci.type fun xs body => do
    let mut old := #[]
    let mut fresh := #[]
    let mut data : Array String := #[]
    let mut hyps : Array String := #[]
    let mut same := false
    for x in xs do
      let ty ← inferType x
      let key := shapeText (ty.replaceFVars old fresh)
      let prop ← isProp ty
      let tag := if prop then "hyp" ++ toString hyps.size else "var" ++ toString data.size
      if prop then
        hyps := hyps.push key
        if ty == body then same := true
      else data := data.push key
      old := old.push x
      fresh := fresh.push (.fvar ⟨Name.mkSimple tag⟩)
    let mut reflexive := body.isConstOf `True
    if body.isAppOfArity `Eq 3 || body.isAppOfArity `Iff 2 then
      let args := body.getAppArgs
      reflexive := args[args.size-2]! == args[args.size-1]!
    let mut bound := Json.null
    if body.isAppOfArity `LE.le 4 then
      let args := body.getAppArgs
      if args[0]!.isConstOf `Nat then
        if let some n ← getNatValue? args[3]! then
          bound := Json.mkObj [("lhs",toJson (shapeText (args[2]!.replaceFVars old fresh))),("upper",toJson n)]
    return Json.mkObj [("bound",bound),("data",toJson data),("premises",toJson hyps),("conclusion",toJson (shapeText (body.replaceFVars old fresh))),("returns_premise",toJson same),("reflexive",toJson reflexive)]
  logInfo m!"S5SHAPE {result.compress}"
