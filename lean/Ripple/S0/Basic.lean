module
public import Init

@[expose] public section

namespace S0

/-- Four binary entries, in column order. -/
structure Row where
  x : Bool
  y : Bool
  z : Bool
  w : Bool

def Row.weight (r : Row) : Nat :=
  r.x.toNat + r.y.toNat + r.z.toNat + r.w.toNat

def common (a b c : Row) : Row :=
  ⟨a.x && b.x && c.x, a.y && b.y && c.y, a.z && b.z && c.z, a.w && b.w && c.w⟩

/-- The four possible choices of three distinct columns. -/
def hasTriple (r : Row) : Bool :=
  (r.x && r.y && r.z) || (r.x && r.y && r.w) ||
  (r.x && r.z && r.w) || (r.y && r.z && r.w)

def avoids (a b c : Row) : Prop := hasTriple (common a b c) = false

structure Board where
  a : Row
  b : Row
  c : Row
  d : Row

def Board.weight (m : Board) : Nat :=
  m.a.weight + m.b.weight + m.c.weight + m.d.weight

/-- All four choices of three distinct rows, each tested against all column triples. -/
def Board.valid (m : Board) : Prop :=
  avoids m.b m.c m.d ∧ avoids m.a m.c m.d ∧ avoids m.a m.b m.d ∧ avoids m.a m.b m.c

def MaxWeight (k : Nat) : Prop :=
  (∀ m : Board, m.valid → m.weight ≤ k) ∧ (∃ m : Board, m.valid ∧ m.weight = k)

end S0
