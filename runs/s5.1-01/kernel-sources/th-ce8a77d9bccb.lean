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
checked_prop weightedListCapacity "∀ (A B : List Nat) (f : Nat → Nat → Nat) (p c : Nat → Nat), (∀ b ∈ B, (A.map (fun a => f a b)).sum ≤ c b) → (A.map (fun a => (B.map (fun b => p b * f a b)).sum)).sum ≤ (B.map (fun b => p b * c b)).sum" "by\n  intro A B f p c h\n  rw [weightedListTranspose]\n  have hm (k : Nat) (g : Nat → Nat) (L : List Nat) : (L.map (fun a => k * g a)).sum = k * (L.map g).sum := by\n    induction L with\n    | nil => simp\n    | cons a L ih => simp [ih, Nat.mul_add]\n  induction B with\n  | nil => simp\n  | cons b B ih =>\n    simp only [List.map_cons, List.sum_cons]\n    rw [hm]\n    exact Nat.add_le_add (Nat.mul_le_mul_left _ (h b (by simp))) (ih (fun x hx => h x (by simp [hx])))"
#print axioms weightedListTranspose
#print axioms weightedListCapacity
trace_use weightedListCapacity weightedListTranspose
