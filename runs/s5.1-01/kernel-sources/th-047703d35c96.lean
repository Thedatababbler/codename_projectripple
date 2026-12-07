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

checked_prop listPointColumnSwap "∀ {α β : Type} (rs : List α) (cs : List β) (f : α → β → Nat), (rs.map (fun r => (cs.map (f r)).sum)).sum = (cs.map (fun c => (rs.map (fun r => f r c)).sum)).sum" "by\n  intro α β rs cs f\n  have split : ∀ (xs : List β) (g h : β → Nat), (xs.map (fun x => g x + h x)).sum = (xs.map g).sum + (xs.map h).sum := by\n    intro xs g h\n    induction xs with\n    | nil => rfl\n    | cons x xs ih =>\n      simp only [List.map_cons, List.sum_cons, ih]\n      omega\n  induction rs with\n  | nil =>\n    simp only [List.map_nil, List.sum_nil]\n    induction cs with\n    | nil => rfl\n    | cons c cs ih => simpa only [List.map_cons, List.sum_cons, Nat.zero_add] using ih\n  | cons r rs ih =>\n    simp only [List.map_cons, List.sum_cons]\n    rw [split, ih]"
#print axioms listPointColumnSwap
