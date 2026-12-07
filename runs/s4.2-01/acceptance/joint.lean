module
public meta import Lean
public import Std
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

@[expose] public def candidates : List (List Nat) := [[5,5,5,5,5,6,6,6,6,6,6,6,6,6,7,7,7,7,7,7,7,7,7],[5,5,5,5,6,6,6,6,6,6,6,6,6,6,6,7,7,7,7,7,7,7,7],[5,5,5,6,6,6,6,6,6,6,6,6,6,6,6,6,7,7,7,7,7,7,7],[5,5,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,7,7,7,7,7,7],[5,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,7,7,9],[5,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,7,7,7,7,7],[6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,7,9],[6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,7,7,8],[6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,6,7,7,7,7]]
@[expose] public def allowed : List (Nat × Nat) := [(7,8),(7,9),(7,10),(7,11),(7,12),(7,13),(8,8),(8,9),(8,10),(8,11),(8,12),(9,9),(9,10),(9,11),(10,10)]
@[expose] public def pairDegrees : List Nat → List (Nat × Nat)
  | [] => []
  | d :: ds => ds.map (fun e => (d,e)) ++ pairDegrees ds
@[expose] public def feature (p : List Nat) : Nat := p.count 5
@[expose] public def removed : List Nat := [2,3,4,5]
public theorem finiteCheck : ∀ p ∈ candidates, ∀ q ∈ allowed, q ∈ pairDegrees p → feature p ∉ removed := by decide
public theorem jointBridge (p : List Nat) (q : Nat × Nat)
    (hp : p ∈ candidates) (hq : q ∈ allowed) (hs : q ∈ pairDegrees p) : feature p ∉ removed :=
  finiteCheck p hp q hq hs
#print axioms finiteCheck
#print axioms jointBridge
trace_use jointBridge finiteCheck
