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

checked_prop sevenPointBudgetArithmetic "∀ (d e : Fin 7 → Nat), (∀ i, 10 ≤ d i) → (∀ i, d i + 2 * e i ≤ 15) → 16 ≤ e 0 + e 1 + e 2 + e 3 + e 4 + e 5 + e 6 → False" "by\n  intro d e hd he hs\n  have h0 : e 0 ≤ 2 := by have := hd 0; have := he 0; omega\n  have h1 : e 1 ≤ 2 := by have := hd 1; have := he 1; omega\n  have h2 : e 2 ≤ 2 := by have := hd 2; have := he 2; omega\n  have h3 : e 3 ≤ 2 := by have := hd 3; have := he 3; omega\n  have h4 : e 4 ≤ 2 := by have := hd 4; have := he 4; omega\n  have h5 : e 5 ≤ 2 := by have := hd 5; have := he 5; omega\n  have h6 : e 6 ≤ 2 := by have := hd 6; have := he 6; omega\n  omega"
#print axioms sevenPointBudgetArithmetic
