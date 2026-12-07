module
public meta import Lean
public import Std
namespace Study
public abbrev Ruler := List Nat
@[expose] public def diffs : List Nat → List Nat
  | [] => []
  | x :: xs => (xs.map (fun y => y-x)) ++ diffs xs
@[expose] public def span (a : Ruler) : Nat := a.getLastD 0
@[expose] public def Golomb (a : Ruler) : Prop := a.head? = some 0 ∧ a.Pairwise (· < ·) ∧ (diffs a).Nodup
@[expose] public def Family (a : Ruler) : Prop := a.length = 29 ∧ Golomb a
end Study
open Study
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

checked_prop recursive_sub_diffs_mem_iff "∀ (D : List Nat → List Nat), D [] = [] → (∀ (x : Nat) (xs : List Nat), D (x :: xs) = xs.map (fun y => y - x) ++ D xs) → ∀ (xs : List Nat), xs.Pairwise (· < ·) → ∀ d : Nat, d ∈ D xs ↔ ∃ a b : Nat, a ∈ xs ∧ b ∈ xs ∧ a < b ∧ d = b - a" "by\n  intro D hn hc xs\n  induction xs with\n  | nil => simp [hn]\n  | cons x xs ih =>\n    intro hs d\n    have hp := List.pairwise_cons.mp hs\n    rw [hc, List.mem_append, List.mem_map, ih hp.2]\n    constructor\n    · intro h\n      rcases h with ⟨b, hb, he⟩ | ⟨a,b,ha,hb,hab,he⟩\n      · exact ⟨x,b,by simp,List.mem_cons_of_mem _ hb,hp.1 _ hb,he.symm⟩\n      · exact ⟨a,b,List.mem_cons_of_mem _ ha,List.mem_cons_of_mem _ hb,hab,he⟩\n    · rintro ⟨a,b,ha,hb,hab,he⟩\n      rcases List.mem_cons.mp hb with hbx | hb\n      · rcases List.mem_cons.mp ha with hax | ha\n        · omega\n        · have := hp.1 a ha\n          omega\n      · rcases List.mem_cons.mp ha with hax | ha\n        · subst a\n          exact Or.inl ⟨b,hb,he.symm⟩\n        · exact Or.inr ⟨a,b,ha,hb,hab,he⟩"
checked_prop recursive_sub_diffs_nodup_iff_endpoints "∀ (D : List Nat → List Nat), D [] = [] → (∀ (x : Nat) (xs : List Nat), D (x :: xs) = xs.map (fun y => y - x) ++ D xs) → ∀ (xs : List Nat), xs.Pairwise (· < ·) → ((D xs).Nodup ↔ ∀ a b c e : Nat, a ∈ xs → b ∈ xs → c ∈ xs → e ∈ xs → a < b → c < e → b - a = e - c → a = c ∧ b = e)" "by\n  intro D hnil hcons\n  have mapND : ∀ (ys : List Nat) (x : Nat), ys.Pairwise (· < ·) → (∀ y ∈ ys, x < y) → (ys.map (fun y => y - x)).Nodup := by\n    intro ys\n    induction ys with\n    | nil => simp\n    | cons y ys ih =>\n      intro x hs hx\n      have hs' := List.pairwise_cons.mp hs\n      have hxy := hx y (List.mem_cons_self ..)\n      have ht : ∀ z ∈ ys, x < z := fun z hz => hx z (List.mem_cons_of_mem _ hz)\n      rw [List.map_cons, List.nodup_cons]\n      refine ⟨?_, ih x hs'.2 ht⟩\n      intro hm\n      obtain ⟨z, hz, he⟩ := List.mem_map.mp hm\n      have hyz := hs'.1 z hz\n      omega\n  intro xs\n  induction xs with\n  | nil => simp [hnil]\n  | cons x xs ih =>\n    intro hs\n    obtain ⟨hx, ht⟩ := List.pairwise_cons.mp hs\n    have mt := recursive_sub_diffs_mem_iff D hnil hcons xs ht\n    have tx : ∀ y ∈ xs, y ≠ x := fun y hy => Nat.ne_of_gt (hx y hy)\n    have lb : ∀ y ∈ x :: xs, x ≤ y := by\n      intro y hy\n      rcases List.mem_cons.mp hy with rfl | hy\n      · exact Nat.le_refl _\n      · exact Nat.le_of_lt (hx y hy)\n    rw [hcons, List.nodup_append]\n    constructor\n    · rintro ⟨_, hn, hd⟩ a b c e ha hb hc he hab hce heq\n      have hb' : b ∈ xs := by\n        rcases List.mem_cons.mp hb with rfl | h\n        · have h := lb a ha\n          omega\n        · exact h\n      have he' : e ∈ xs := by\n        rcases List.mem_cons.mp he with rfl | h\n        · have h := lb c hc\n          omega\n        · exact h\n      rcases List.mem_cons.mp ha with rfl | ha'\n      · rcases List.mem_cons.mp hc with rfl | hc'\n        · exact ⟨rfl, by omega⟩\n        · exact False.elim (hd _ (List.mem_map.mpr ⟨b, hb', rfl⟩) _ ((mt _).mpr ⟨c, e, hc', he', hce, rfl⟩) heq)\n      · rcases List.mem_cons.mp hc with rfl | hc'\n        · exact False.elim (hd _ (List.mem_map.mpr ⟨e, he', rfl⟩) _ ((mt _).mpr ⟨a, b, ha', hb', hab, rfl⟩) heq.symm)\n        · exact (ih ht).mp hn a b c e ha' hb' hc' he' hab hce heq\n    · intro h\n      refine ⟨mapND xs x ht hx, (ih ht).mpr ?_, ?_⟩\n      · intro a b c e ha hb hc he hab hce heq\n        exact h a b c e (List.mem_cons_of_mem _ ha) (List.mem_cons_of_mem _ hb) (List.mem_cons_of_mem _ hc) (List.mem_cons_of_mem _ he) hab hce heq\n      · intro u hu v hv huv\n        obtain ⟨b, hb, hbu⟩ := List.mem_map.mp hu\n        obtain ⟨c, e, hc, he, hce, hve⟩ := (mt v).mp hv\n        have hh := h x b c e (List.mem_cons_self ..) (List.mem_cons_of_mem _ hb) (List.mem_cons_of_mem _ hc) (List.mem_cons_of_mem _ he) (hx b hb) hce (hbu.trans (huv.trans hve))\n        exact tx c hc hh.1.symm"
checked_prop positive_diff_injective_iff_no_occupied_translate "∀ P : Nat → Prop, (∀ a b c e : Nat, P a → P b → P c → P e → a < b → c < e → b - a = e - c → a = c ∧ b = e) ↔ (∀ a c d : Nat, a < c → 0 < d → P a → P (a + d) → P c → P (c + d) → False)" "by\n  intro P\n  constructor\n  · intro h a c d hac hd ha hb hc he\n    have h' := h a (a+d) c (c+d) ha hb hc he (by omega) (by omega) (by omega)\n    omega\n  · intro h a b c e ha hb hc he hab hce hdiff\n    rcases Nat.lt_trichotomy a c with hac | hac | hca\n    · exfalso\n      have hb' : P (a + (b-a)) := by\n        have q : a + (b-a) = b := by omega\n        rw [q]\n        exact hb\n      have he' : P (c + (b-a)) := by\n        have q : c + (b-a) = e := by omega\n        rw [q]\n        exact he\n      exact h a c (b-a) hac (by omega) ha hb' hc he'\n    · exact ⟨hac, by omega⟩\n    · exfalso\n      have hb' : P (a + (b-a)) := by\n        have q : a + (b-a) = b := by omega\n        rw [q]\n        exact hb\n      have he' : P (c + (b-a)) := by\n        have q : c + (b-a) = e := by omega\n        rw [q]\n        exact he\n      exact h c a (b-a) hca (by omega) hc he' ha hb'"
checked_prop recursive_sub_diffs_nodup_iff_no_occupied_translate "∀ (D : List Nat → List Nat), D [] = [] → (∀ (x : Nat) (xs : List Nat), D (x :: xs) = xs.map (fun y => y - x) ++ D xs) → ∀ (xs : List Nat), xs.Pairwise (· < ·) → ((D xs).Nodup ↔ ∀ a c d : Nat, a < c → 0 < d → a ∈ xs → a + d ∈ xs → c ∈ xs → c + d ∈ xs → False)" "by\n  intro D hnil hcons xs hxs\n  exact (recursive_sub_diffs_nodup_iff_endpoints D hnil hcons xs hxs).trans (positive_diff_injective_iff_no_occupied_translate (fun a => a ∈ xs))"
#print axioms recursive_sub_diffs_mem_iff
#print axioms recursive_sub_diffs_nodup_iff_endpoints
#print axioms positive_diff_injective_iff_no_occupied_translate
#print axioms recursive_sub_diffs_nodup_iff_no_occupied_translate
trace_use recursive_sub_diffs_nodup_iff_no_occupied_translate recursive_sub_diffs_mem_iff
trace_use recursive_sub_diffs_nodup_iff_no_occupied_translate recursive_sub_diffs_nodup_iff_endpoints
trace_use recursive_sub_diffs_nodup_iff_no_occupied_translate positive_diff_injective_iff_no_occupied_translate
