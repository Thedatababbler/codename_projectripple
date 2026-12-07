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
checked_prop frontierBitAndBridge "∀ c d i : Nat, (c &&& d).testBit i = (c.testBit i && d.testBit i)" "by\n  exact Nat.testBit_and"
checked_prop frontierMarkedFirstMoment "∀ (c : Nat) (m : Matrix), (m.map (fun d => pop (c &&& d))).sum = (((List.range 13).filter (fun i => c.testBit i)).map (fun i => m.countP (fun d => d.testBit i))).sum" "by\n  intro c m\n  have hcount : ∀ (xs : List Nat) (p : Nat → Bool), xs.countP p = (xs.map (fun x => if p x then 1 else 0)).sum := by\n    intro xs p\n    induction xs with\n    | nil => rfl\n    | cons x xs ih =>\n      cases hx : p x <;> simp [List.countP_cons, hx, ih, Nat.add_comm]\n  have hfilter : ∀ (rs : List Nat), (rs.map (fun i => (m.map (fun d => if c.testBit i && d.testBit i then 1 else 0)).sum)).sum = ((rs.filter (fun i => c.testBit i)).map (fun i => m.countP (fun d => d.testBit i))).sum := by\n    intro rs\n    induction rs with\n    | nil => rfl\n    | cons i rs ih =>\n      cases hi : c.testBit i with\n      | false =>\n        have hz : (m.map (fun _ => (0 : Nat))).sum = 0 := by\n          induction m with\n          | nil => rfl\n          | cons d m ihz => simp [ihz]\n        simpa [hi, hz] using ih\n      | true =>\n        simp [hi, ih, hcount m (fun d => d.testBit i)]\n  calc\n    _ = (m.map (fun d => ((List.range 13).map (fun i => if c.testBit i && d.testBit i then 1 else 0)).sum)).sum := by\n      simp only [pop, hcount, frontierBitAndBridge]\n    _ = _ := (listPointColumnSwap m (List.range 13) (fun d i => if c.testBit i && d.testBit i then 1 else 0)).trans (hfilter _)"
#print axioms listPointColumnSwap
#print axioms frontierBitAndBridge
#print axioms frontierMarkedFirstMoment
trace_use frontierMarkedFirstMoment listPointColumnSwap
trace_use frontierMarkedFirstMoment frontierBitAndBridge
