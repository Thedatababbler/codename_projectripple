module
public import Std
namespace Frontier

public abbrev Matrix := List Nat
@[expose] public def pop (c : Nat) : Nat := (List.range 13).countP (fun i => c.testBit i)
@[expose] public def weight (m : Matrix) : Nat := (m.map pop).sum
@[expose] public def triples : List Nat := (List.range 13).flatMap fun i =>
  (List.range i).flatMap fun j => (List.range j).map fun k => 2^i + 2^j + 2^k
@[expose] public def covers (t c : Nat) : Bool := (c &&& t) == t
@[expose] public def validB (m : Matrix) : Bool :=
  m.all (· < 8192) && triples.all (fun t => m.countP (covers t) ≤ 2)
public abbrev Valid (m : Matrix) : Prop := validB m = true
@[expose] public def Upper22 : Prop := ∀ m : Matrix, m.length = 22 → Valid m → weight m ≤ 137

public theorem weight_append (a b : Matrix) : weight (a ++ b) = weight a + weight b := by
  simp [weight, List.sum_append]
public theorem weight_cons (a : Nat) (b : Matrix) : weight (a :: b) = pop a + weight b := by
  simp [weight]
public theorem valid_drop (a b : Matrix) (c : Nat) (h : Valid (a ++ c :: b)) :
    Valid (a ++ b) := by
  simp only [Valid, validB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at *
  constructor
  · intro x hx
    apply h.1
    simp only [List.mem_append, List.mem_cons] at hx ⊢
    grind
  · intro t ht
    have ht' := h.2 t ht
    simp only [List.countP_append, List.countP_cons] at ht' ⊢
    omega

private theorem charge (E : Nat) (m : Matrix) (h : ∀ c ∈ m, E ≤ 137 + pop c) :
    m.length * E ≤ m.length * 137 + weight m := by
  induction m with
  | nil => simp [weight]
  | cons c cs ih =>
    have hx := h c (by simp)
    have hi := ih (fun x hx => h x (by simp [hx]))
    simp only [List.length_cons, Nat.succ_mul, weight_cons]
    omega

private theorem lightCount (m : Matrix) (h : ∀ c ∈ m, 6 ≤ pop c) :
    7 * m.length ≤ weight m + m.countP (fun c => pop c == 6) := by
  induction m with
  | nil => simp [weight]
  | cons c cs ih =>
    have hx := h c (by simp)
    have hi := ih (fun x hx => h x (by simp [hx]))
    simp only [List.length_cons, Nat.mul_succ, weight_cons, List.countP_cons]
    by_cases hc : pop c = 6 <;> simp [hc] <;> omega

public theorem deletionBound (up : Upper22) (m : Matrix) (hn : m.length = 23) (hv : Valid m) :
    weight m ≤ 143 ∧ (weight m = 143 →
      (∀ c ∈ m, 6 ≤ pop c) ∧ 18 ≤ m.countP (fun c => pop c == 6)) := by
  have one : ∀ c ∈ m, weight m ≤ 137 + pop c := by
    intro c hc
    obtain ⟨a,b,rfl⟩ := List.append_of_mem hc
    have hlen : (a ++ b).length = 22 := by simp at hn ⊢; omega
    have h := up (a ++ b) hlen (valid_drop a b c hv)
    rw [weight_append] at h ⊢
    rw [weight_cons]
    omega
  have hsum := charge (weight m) m one
  rw [hn] at hsum
  refine ⟨by omega, ?_⟩
  intro he
  have h6 : ∀ c ∈ m, 6 ≤ pop c := fun c hc => by have := one c hc; omega
  have hl := lightCount m h6
  rw [hn, he] at hl
  exact ⟨h6, by omega⟩

public theorem drop_six (a b : Matrix) (c : Nat)
    (h : weight (a ++ c :: b) = 143) (hc : pop c = 6) :
    weight (a ++ b) = 137 := by
  rw [weight_append, weight_cons, hc] at h
  rw [weight_append]; omega

public theorem attain_iff_extend (up : Upper22) :
    (∃ m : Matrix, m.length = 23 ∧ Valid m ∧ weight m = 143) ↔
    (∃ core : Matrix, ∃ c : Nat, core.length = 22 ∧ Valid core ∧
      weight core = 137 ∧ pop c = 6 ∧ Valid (c :: core)) := by
  constructor
  · rintro ⟨m, hn, hv, he⟩
    have h := ((deletionBound up m hn hv).2 he).2
    have pos : 0 < m.countP (fun c => pop c == 6) := by omega
    obtain ⟨c, hc, hp⟩ := List.countP_pos_iff.mp pos
    have h6 : pop c = 6 := by simpa using hp
    obtain ⟨a,b,rfl⟩ := List.append_of_mem hc
    refine ⟨a ++ b, c, ?_, valid_drop a b c hv, drop_six a b c he h6, h6, ?_⟩
    · simp at hn ⊢; omega
    · have perm : (a ++ c :: b).Perm (c :: (a ++ b)) := List.perm_middle
      unfold Valid validB at hv ⊢
      rw [← perm.all_eq]
      simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hv ⊢
      exact ⟨hv.1, fun t ht => (List.Perm.countP_eq (covers t) perm) ▸ hv.2 t ht⟩
  · rintro ⟨core,c,hn,_,he,h6,hv⟩
    exact ⟨c :: core, by simp [hn], hv, by rw [weight_cons, h6, he]⟩

end Frontier
#print axioms Frontier.deletionBound
#print axioms Frontier.drop_six

#print axioms Frontier.attain_iff_extend
