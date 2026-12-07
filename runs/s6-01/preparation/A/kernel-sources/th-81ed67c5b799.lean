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

checked_prop weighted_profile_gap_table "let b : Nat → Nat → Nat := fun n k => if k = 0 then 1 else if k = 1 then n else if k = 2 then n*(n-1)/2 else n*(n-1)*(n-2)/6; let v := fun k d (w : List Nat) j => ((List.range 4).map (fun i => w[i]! * b (d-j) (3-i) * b j i)).sum; let low := fun k d w L => (List.range (14-k)).all (fun j => if j ≤ d ∧ d-j ≤ k then decide (L ≤ v k d w j) else true); ([ (11,6,0,[1,0,2,0],10,10,209), (10,7,1,[1,0,1,0],8,15,180), (9,8,1,[1,0,1,0],8,25,192), (9,7,2,[3,0,2,0],20,36,468), (8,8,1,[12,0,7,1],76,220,1812), (8,7,3,[7,0,4,1],44,77,1052) ] : List (Nat × Nat × Nat × List Nat × Nat × Nat × Nat)).all (fun (k,d,n,w,L,M,U) => low k 6 w L && low k d w M && decide (((List.range 4).map (fun i => w[i]! * (if i = 0 then 1 else 2) * b k (3-i) * b (13-k) i)).sum = U) && decide (U < (22-n)*L+n*M)) = true" "by decide +kernel"
#print axioms weighted_profile_gap_table
