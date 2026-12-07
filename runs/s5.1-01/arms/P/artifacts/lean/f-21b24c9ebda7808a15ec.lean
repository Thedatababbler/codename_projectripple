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

checked_prop frontierCoversIntersection "∀ t c d : Nat, covers t (c &&& d) = true ↔ covers t c = true ∧ covers t d = true" "by\n  intro t c d\n  simp only [covers, beq_iff_eq]\n  constructor\n  · intro h\n    constructor\n    · calc\n        c &&& t = c &&& ((c &&& d) &&& t) := congrArg (fun x => c &&& x) h.symm\n        _ = (c &&& (c &&& d)) &&& t := (Nat.and_assoc _ _ _).symm\n        _ = (c &&& d) &&& t := by rw [← Nat.and_assoc, Nat.and_self]\n        _ = t := h\n    · calc\n        d &&& t = d &&& ((c &&& d) &&& t) := congrArg (fun x => d &&& x) h.symm\n        _ = (d &&& (c &&& d)) &&& t := (Nat.and_assoc _ _ _).symm\n        _ = (c &&& d) &&& t := by rw [Nat.and_comm c d, ← Nat.and_assoc, Nat.and_self, Nat.and_comm d c]\n        _ = t := h\n  · rintro ⟨hc, hd⟩\n    rw [Nat.and_assoc, hd, hc]"
checked_prop frontierTripleIncidenceSwap "∀ (m ts : List Nat), (m.map (fun c => ts.countP (fun t => covers t c))).sum = (ts.map (fun t => m.countP (fun c => covers t c))).sum" "by\n  have step : ∀ (m ts : List Nat) (c : Nat),\n      (ts.map (fun t => (c :: m).countP (fun d => covers t d))).sum =\n        (ts.map (fun t => m.countP (fun d => covers t d))).sum + ts.countP (fun t => covers t c) := by\n    intro m ts c\n    induction ts with\n    | nil => simp\n    | cons t ts ih =>\n      simp only [List.map_cons, List.sum_cons, List.countP_cons (a := t), ih]\n      rw [List.countP_cons (a := c)]\n      omega\n  intro m ts\n  induction m with\n  | nil =>\n    simp only [List.map_nil, List.sum_nil, List.countP_nil]\n    induction ts with\n    | nil => rfl\n    | cons t ts ih => simpa only [List.map_cons, List.sum_cons, Nat.zero_add] using ih\n  | cons c m ih =>\n    rw [List.map_cons, List.sum_cons, step, ih, Nat.add_comm]"
checked_prop frontierMapSumBoundTwo "∀ (xs : List Nat) (g : Nat → Nat), (∀ x ∈ xs, g x ≤ 2) → (xs.map g).sum ≤ 2 * xs.length" "by\n  intro xs g\n  induction xs with\n  | nil => simp\n  | cons x xs ih =>\n    intro h\n    have hx := h x (by simp)\n    have ht := ih (fun y hy => h y (by simp [hy]))\n    simp only [List.map_cons, List.sum_cons, List.length_cons]\n    omega"
checked_prop frontierFilteredTripleCapacity "∀ (m : Matrix) (f : Nat → Bool), Valid m → (m.map (fun c => (triples.filter f).countP (fun t => covers t c))).sum ≤ 2 * (triples.filter f).length" "by\n  intro m f hv\n  rw [frontierTripleIncidenceSwap]\n  apply frontierMapSumBoundTwo\n  intro t ht\n  have hm : t ∈ triples := (List.mem_filter.mp ht).1\n  change validB m = true at hv\n  unfold validB at hv\n  simp only [Bool.and_eq_true] at hv\n  first\n  | exact of_decide_eq_true (List.all_eq_true.mp hv.2 t hm)\n  | exact of_decide_eq_true (List.all_eq_true.mp hv.2.2 t hm)\n  | exact of_decide_eq_true (List.all_eq_true.mp hv.2.1 t hm)\n  | exact of_decide_eq_true (List.all_eq_true.mp hv.1.2 t hm)\n  | exact of_decide_eq_true (List.all_eq_true.mp hv t hm)\n  | trace_state; fail \"inspect validB\""
checked_prop frontierMarkedTripleCapacity "∀ (c : Nat) (m : Matrix) (f : Nat → Bool), Valid (c :: m) → (∀ t, f t = true → covers t c = true) → (m.map (fun d => (triples.filter f).countP (fun t => covers t d))).sum ≤ (triples.filter f).length" "by\n  intro c m f hv hf\n  have aux : ∀ ts : List Nat, (∀ t ∈ ts, covers t c = true) → ts.countP (fun t => covers t c) = ts.length := by\n    intro ts\n    induction ts with\n    | nil => simp\n    | cons t ts ih =>\n      intro h\n      have ht := h t (by simp)\n      have hs := ih (fun u hu => h u (by simp [hu]))\n      simp [ht, hs]\n  have hc := aux (triples.filter f) (fun t ht => hf t (List.mem_filter.mp ht).2)\n  have h := frontierFilteredTripleCapacity (c :: m) f hv\n  simp only [List.map_cons, List.sum_cons, hc] at h\n  omega"
checked_prop frontierMarkedIntersectionTripleCapacity "∀ (c : Nat) (m : Matrix), Valid (c :: m) → (m.map (fun d => triples.countP (fun t => covers t (c &&& d)))).sum ≤ (triples.filter (fun t => covers t c)).length" "by\n  intro c m hv\n  have h (d : Nat) (l : List Nat) : (l.filter (fun t => covers t c)).countP (fun t => covers t d) = l.countP (fun t => covers t (c &&& d)) := by\n    induction l with\n    | nil => rfl\n    | cons t l ih =>\n      have e := frontierCoversIntersection t c d\n      cases hc : covers t c <;> cases hd : covers t d <;> cases hi : covers t (c &&& d) <;> simp_all [List.filter_cons, List.countP_cons]\n  have hb := frontierMarkedTripleCapacity c m (fun t => covers t c) hv (by intro t ht; exact ht)\n  simpa only [h] using hb"
#print axioms frontierCoversIntersection
#print axioms frontierTripleIncidenceSwap
#print axioms frontierMapSumBoundTwo
#print axioms frontierFilteredTripleCapacity
#print axioms frontierMarkedTripleCapacity
#print axioms frontierMarkedIntersectionTripleCapacity
trace_use frontierMarkedIntersectionTripleCapacity frontierCoversIntersection
trace_use frontierMarkedIntersectionTripleCapacity frontierTripleIncidenceSwap
trace_use frontierMarkedIntersectionTripleCapacity frontierMapSumBoundTwo
trace_use frontierMarkedIntersectionTripleCapacity frontierFilteredTripleCapacity
trace_use frontierMarkedIntersectionTripleCapacity frontierMarkedTripleCapacity
