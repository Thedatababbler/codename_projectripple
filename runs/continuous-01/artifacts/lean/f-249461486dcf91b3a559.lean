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

checked_prop heavy_support_11_exact_profiles "∀ (a b c d e : Nat), a + 2*b + 3*c + 4*d + 5*e = 35 → b + 3*c + 6*d + 10*e ≤ 40 → 11 ≤ a+b+c+d+e ∧ (a+b+c+d+e = 11 → (a=0 ∧ b=0 ∧ c=9 ∧ d=2 ∧ e=0) ∨ (a=0 ∧ b=1 ∧ c=7 ∧ d=3 ∧ e=0) ∨ (a=0 ∧ b=0 ∧ c=10 ∧ d=0 ∧ e=1))" "by\n  intro a b c d e hs hp\n  constructor\n  · omega\n  · intro hn\n    have h : 3*a+b+e ≤ 1 := by omega\n    by_cases hb : b = 0\n    · by_cases he : e = 0 <;> omega\n    · omega"
#print axioms heavy_support_11_exact_profiles
