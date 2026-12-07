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

checked_prop degree143_residual_pair_capacity "∀ (l : List (Nat × Nat)), l.length = 11 → (∀ p ∈ l, p.1 ≤ 2 ∧ 4*p.1 + 5*p.2 ≤ 22) → (l.map (fun p => p.1 + p.2)).sum = 50 → False" "by\n  have bound : ∀ (l : List (Nat × Nat)), (∀ p ∈ l, p.1 ≤ 2 ∧ 4*p.1 + 5*p.2 ≤ 22) → (l.map (fun p => p.1 + p.2)).sum ≤ 4*l.length := by\n    intro l\n    induction l with\n    | nil => simp\n    | cons p l ih =>\n      intro H\n      have hp := H p (by simp)\n      have ht := ih (by\n        intro q hq\n        apply H q\n        simp [hq])\n      simp only [List.map_cons, List.sum_cons, List.length_cons]\n      omega\n  intro l hn hcap hs\n  have hb := bound l hcap\n  omega"
#print axioms degree143_residual_pair_capacity
