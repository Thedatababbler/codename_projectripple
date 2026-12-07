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

checked_prop frontierTripleIncidenceSwap "∀ (m ts : List Nat), (m.map (fun c => ts.countP (fun t => covers t c))).sum = (ts.map (fun t => m.countP (fun c => covers t c))).sum" "by\n  have step : ∀ (m ts : List Nat) (c : Nat),\n      (ts.map (fun t => (c :: m).countP (fun d => covers t d))).sum =\n        (ts.map (fun t => m.countP (fun d => covers t d))).sum + ts.countP (fun t => covers t c) := by\n    intro m ts c\n    induction ts with\n    | nil => simp\n    | cons t ts ih =>\n      simp only [List.map_cons, List.sum_cons, List.countP_cons (a := t), ih]\n      rw [List.countP_cons (a := c)]\n      omega\n  intro m ts\n  induction m with\n  | nil =>\n    simp only [List.map_nil, List.sum_nil, List.countP_nil]\n    induction ts with\n    | nil => rfl\n    | cons t ts ih => simpa only [List.map_cons, List.sum_cons, Nat.zero_add] using ih\n  | cons c m ih =>\n    rw [List.map_cons, List.sum_cons, step, ih, Nat.add_comm]"
checked_prop frontierMapSumBoundTwo "∀ (xs : List Nat) (g : Nat → Nat), (∀ x ∈ xs, g x ≤ 2) → (xs.map g).sum ≤ 2 * xs.length" "by\n  intro xs g\n  induction xs with\n  | nil => simp\n  | cons x xs ih =>\n    intro h\n    have hx := h x (by simp)\n    have ht := ih (fun y hy => h y (by simp [hy]))\n    simp only [List.map_cons, List.sum_cons, List.length_cons]\n    omega"
checked_prop frontierFilteredTripleCapacity "∀ (m : Matrix) (f : Nat → Bool), Valid m → (m.map (fun c => (triples.filter f).countP (fun t => covers t c))).sum ≤ 2 * (triples.filter f).length" "by\n  intro m f hv\n  rw [frontierTripleIncidenceSwap]\n  apply frontierMapSumBoundTwo\n  intro t ht\n  have hm : t ∈ triples := (List.mem_filter.mp ht).1\n  change validB m = true at hv\n  unfold validB at hv\n  simp only [Bool.and_eq_true] at hv\n  first\n  | exact of_decide_eq_true (List.all_eq_true.mp hv.2 t hm)\n  | exact of_decide_eq_true (List.all_eq_true.mp hv.2.2 t hm)\n  | exact of_decide_eq_true (List.all_eq_true.mp hv.2.1 t hm)\n  | exact of_decide_eq_true (List.all_eq_true.mp hv.1.2 t hm)\n  | exact of_decide_eq_true (List.all_eq_true.mp hv t hm)\n  | trace_state; fail \"inspect validB\""
checked_prop frontierMarkedTripleCapacity "∀ (c : Nat) (m : Matrix) (f : Nat → Bool), Valid (c :: m) → (m.map (fun b => (triples.filter (fun t => covers t c && f t)).countP (fun t => covers t b))).sum ≤ (triples.filter (fun t => covers t c && f t)).length" "by\n  intro c m f hv\n  let s := triples.filter (fun t => covers t c && f t)\n  have aux : ∀ l : List Nat, (∀ t ∈ l, covers t c = true) → l.countP (fun t => covers t c) = l.length := by\n    intro l\n    induction l with\n    | nil => rfl\n    | cons t l ih =>\n      intro h\n      have ht := h t (by simp)\n      have hl := ih (fun u hu => h u (by simp [hu]))\n      simp [List.countP_cons, ht, hl]\n  have hs : s.countP (fun t => covers t c) = s.length := by\n    apply aux\n    intro t ht\n    have hh := (List.mem_filter.mp ht).2\n    exact (Bool.and_eq_true.mp hh).1\n  have hc := frontierFilteredTripleCapacity (c :: m) (fun t => covers t c && f t) hv\n  change (s.countP (fun t => covers t c)) + (m.map (fun b => s.countP (fun t => covers t b))).sum ≤ 2 * s.length at hc\n  omega"
#print axioms frontierTripleIncidenceSwap
#print axioms frontierMapSumBoundTwo
#print axioms frontierFilteredTripleCapacity
#print axioms frontierMarkedTripleCapacity
trace_use frontierMarkedTripleCapacity frontierTripleIncidenceSwap
trace_use frontierMarkedTripleCapacity frontierMapSumBoundTwo
trace_use frontierMarkedTripleCapacity frontierFilteredTripleCapacity
