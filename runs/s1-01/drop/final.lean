module
public meta import Lean
public import Ripple.S0.Snapshot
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

checked_prop maxWeightExactlyThirteen "MaxWeight 13" "by\n  have col (x y z : Bool) :\n      x.toNat + y.toNat + z.toNat ≤ 2 + (x && y && z).toNat := by\n    cases x <;> cases y <;> cases z <;> decide\n  have rowBound (r : Row) : hasTriple r = false → r.weight ≤ 2 := by\n    cases r with\n    | mk x y z w =>\n      cases x <;> cases y <;> cases z <;> cases w <;> decide\n  have tripleBound (a b c : Row) (h : avoids a b c) :\n      a.weight + b.weight + c.weight ≤ 10 := by\n    have hr := rowBound (common a b c) h\n    have hx := col a.x b.x c.x\n    have hy := col a.y b.y c.y\n    have hz := col a.z b.z c.z\n    have hw := col a.w b.w c.w\n    simp only [Row.weight, common] at hr ⊢\n    omega\n  refine ⟨?_, ⟨S0.witness, S0.witnessValid⟩⟩\n  intro m hm\n  unfold Board.valid at hm\n  rcases hm with ⟨h₁, h₂, h₃, h₄⟩\n  have t₁ := tripleBound m.b m.c m.d h₁\n  have t₂ := tripleBound m.a m.c m.d h₂\n  have t₃ := tripleBound m.a m.b m.d h₃\n  have t₄ := tripleBound m.a m.b m.c h₄\n  unfold Board.weight\n  omega"
#print axioms maxWeightExactlyThirteen
