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

checked_prop weightedListTranspose "∀ (A B : List Nat) (f : Nat → Nat → Nat), (A.map (fun a => (B.map (f a)).sum)).sum = (B.map (fun b => (A.map (fun a => f a b)).sum)).sum" "by\n  have addsum : ∀ (L : List Nat) (g h : Nat → Nat), (L.map (fun t => g t + h t)).sum = (L.map g).sum + (L.map h).sum := by\n    intro L g h\n    induction L with\n    | nil => rfl\n    | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; omega\n  intro A B f\n  induction A with\n  | nil =>\n    induction B with\n    | nil => rfl\n    | cons b bs ih => simpa [List.map_cons, List.sum_cons] using ih\n  | cons a as ih =>\n    simp only [List.map_cons, List.sum_cons, ih]\n    exact (addsum B (f a) (fun b => (as.map (fun a => f a b)).sum)).symm"
checked_prop weightedListCapacity "∀ (C T : List Nat) (hit : Nat → Nat → Bool) (price cap : Nat → Nat), (∀ t ∈ T, C.countP (fun c => hit c t) ≤ cap t) → (C.map (fun c => (T.map (fun t => if hit c t then price t else 0)).sum)).sum ≤ (T.map (fun t => price t * cap t)).sum" "by\n  intro C T hit price cap H\n  rw [weightedListTranspose C T (fun c t => if hit c t then price t else 0)]\n  have factor (t : Nat) (L : List Nat) : (L.map (fun c => if hit c t then price t else 0)).sum = price t * L.countP (fun c => hit c t) := by\n    induction L with\n    | nil => simp\n    | cons c L ih =>\n      rw [List.map_cons, List.sum_cons, ih, List.countP_cons, Nat.mul_add]\n      cases h : hit c t <;> simp [h, Nat.add_comm]\n  induction T with\n  | nil => simp\n  | cons t T ih =>\n    simp only [List.map_cons, List.sum_cons]\n    rw [factor]\n    exact Nat.add_le_add (Nat.mul_le_mul_left _ (H t (by simp))) (ih (fun u hu => H u (by simp [hu])))"
#print axioms weightedListTranspose
#print axioms weightedListCapacity
trace_use weightedListCapacity weightedListTranspose
