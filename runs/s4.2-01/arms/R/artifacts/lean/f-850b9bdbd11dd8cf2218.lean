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

checked_prop list_double_sum_swap "∀ (xs ys : List Nat) (f : Nat → Nat → Nat), (xs.map (fun x => (ys.map (f x)).sum)).sum = (ys.map (fun y => (xs.map (fun x => f x y)).sum)).sum" "by\n  intro xs ys f\n  have zero : (ys.map (fun _ => (0 : Nat))).sum = 0 := by\n    induction ys with\n    | nil => rfl\n    | cons y ys ih => simp [ih]\n  have add : ∀ (zs : List Nat) (g h : Nat → Nat), (zs.map (fun z => g z + h z)).sum = (zs.map g).sum + (zs.map h).sum := by\n    intro zs g h\n    induction zs with\n    | nil => rfl\n    | cons z zs ih => simp [ih, Nat.add_assoc, Nat.add_left_comm]\n  induction xs with\n  | nil => simpa using zero.symm\n  | cons x xs ih =>\n    simp only [List.map_cons, List.sum_cons]\n    rw [add, ih]"
checked_prop list_weighted_capacity "∀ (cs ts : List Nat) (p : Nat → Nat) (b : Nat → Nat → Bool) (k : Nat), (∀ t ∈ ts, (cs.map (fun c => if b t c then 1 else 0)).sum ≤ k) → (cs.map (fun c => (ts.map (fun t => if b t c then p t else 0)).sum)).sum ≤ (ts.map (fun t => p t * k)).sum" "by\n  intro cs ts p b k h\n  rw [list_double_sum_swap cs ts (fun c t => if b t c then p t else 0)]\n  have scale : ∀ (ds : List Nat) (t : Nat), (ds.map (fun c => if b t c then p t else 0)).sum = p t * (ds.map (fun c => if b t c then 1 else 0)).sum := by\n    intro ds t\n    induction ds with\n    | nil => simp\n    | cons c ds ih =>\n      simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]\n      cases hb : b t c <;> simp [hb]\n  induction ts with\n  | nil => simp\n  | cons t ts ih =>\n    simp only [List.map_cons, List.sum_cons]\n    rw [scale]\n    exact Nat.add_le_add (Nat.mul_le_mul_left _ (h t (by simp))) (ih (fun u hu => h u (by simp [hu])))"
#print axioms list_double_sum_swap
#print axioms list_weighted_capacity
trace_use list_weighted_capacity list_double_sum_swap
