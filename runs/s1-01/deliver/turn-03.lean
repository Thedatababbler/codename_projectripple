module
public meta import Lean
public import Ripple.S0.Snapshot
public import Facts
open S0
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

checked_prop triple_avoidance_weight_bounds "∀ a b c : Row, (avoids a b c → a.weight + b.weight + c.weight ≤ 10) ∧ (a.weight + b.weight + c.weight ≤ 10 → 2 ≤ a.x.toNat + b.x.toNat + c.x.toNat → 2 ≤ a.y.toNat + b.y.toNat + c.y.toNat → 2 ≤ a.z.toNat + b.z.toNat + c.z.toNat → 2 ≤ a.w.toNat + b.w.toNat + c.w.toNat → avoids a b c)" "by\n  intro a b c\n  have ht (r : Row) : hasTriple r = false ↔ r.weight ≤ 2 := by\n    rcases r with ⟨x, y, z, w⟩\n    cases x <;> cases y <;> cases z <;> cases w <;> decide\n  have hb (p q r : Bool) :\n      p.toNat + q.toNat + r.toNat ≤ 2 + (p && q && r).toNat ∧\n      (2 ≤ p.toNat + q.toNat + r.toNat → p.toNat + q.toNat + r.toNat = 2 + (p && q && r).toNat) := by\n    cases p <;> cases q <;> cases r <;> decide\n  have hx := hb a.x b.x c.x\n  have hy := hb a.y b.y c.y\n  have hz := hb a.z b.z c.z\n  have hw := hb a.w b.w c.w\n  simp only [avoids, ht, Row.weight, common]\n  constructor\n  · intro h\n    have hx' := hx.1\n    have hy' := hy.1\n    have hz' := hz.1\n    have hw' := hw.1\n    omega\n  · intro h hxc hyc hzc hwc\n    have hx' := hx.2 hxc\n    have hy' := hy.2 hyc\n    have hz' := hz.2 hzc\n    have hw' := hw.2 hwc\n    omega"
checked_def gridTranspose "Board → Board" "fun m => ⟨⟨m.a.x, m.b.x, m.c.x, m.d.x⟩, ⟨m.a.y, m.b.y, m.c.y, m.d.y⟩, ⟨m.a.z, m.b.z, m.c.z, m.d.z⟩, ⟨m.a.w, m.b.w, m.c.w, m.d.w⟩⟩"
checked_prop transpose_preserves_validity_and_weight "∀ m : Board, ((gridTranspose m).valid ↔ m.valid) ∧ (gridTranspose m).weight = m.weight" "by\n  intro m\n  rcases m with ⟨⟨ax, ay, az, aw⟩, ⟨bx, by, bz, bw⟩, ⟨cx, cy, cz, cw⟩, ⟨dx, dy, dz, dw⟩⟩\n  have hor (p q : Bool) : (p || q) = false ↔ p = false ∧ q = false := by\n    cases p <;> cases q <;> decide\n  have ba (p q r : Bool) : (p && q) && r = (p && (q && r)) := by\n    cases p <;> cases q <;> cases r <;> decide\n  have bc (p q : Bool) : (p && q) = (q && p) := by\n    cases p <;> cases q <;> decide\n  have bl (p q r : Bool) : (p && (q && r)) = (q && (p && r)) := by\n    cases p <;> cases q <;> cases r <;> decide\n  constructor\n  · simp only [gridTranspose, Board.valid, avoids, hasTriple, common, hor, ba, bc, bl, and_assoc, and_comm, and_left_comm]\n  · dsimp only [gridTranspose, Board.weight, Row.weight]\n    omega"
#print axioms gridTranspose
#print axioms transpose_preserves_validity_and_weight
trace_use transpose_preserves_validity_and_weight Facts.result
