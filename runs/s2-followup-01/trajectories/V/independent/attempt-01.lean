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

checked_def FiveRowValid "(Fin 5 → Row) → Prop" "fun m => ∀ i j k : Fin 5, i ≠ j → i ≠ k → j ≠ k → avoids (m i) (m j) (m k)"
checked_def FiveRowWeight "(Fin 5 → Row) → Nat" "fun m => (m 0).weight + (m 1).weight + (m 2).weight + (m 3).weight + (m 4).weight"
checked_def fiveRowCandidate "Fin 5 → Row" "fun i => if i = 0 then ⟨true, true, true, true⟩ else if i = 1 then ⟨false, true, true, true⟩ else if i = 2 then ⟨true, false, true, true⟩ else if i = 3 then ⟨true, true, false, true⟩ else ⟨true, true, true, false⟩"
checked_prop fiveRowWeightAsSum "∀ m : Fin 5 → Row, FiveRowWeight m = Finset.univ.sum (fun i => (m i).weight)" "by\n  intro m\n  simp [FiveRowWeight, Fin.sum_univ_succ, Nat.add_assoc] <;> rfl"
checked_prop fiveFourRowsBound "∀ (m : Fin 5 → Row), FiveRowValid m → ∀ i j k l : Fin 5, i < j → j < k → k < l → (m i).weight + (m j).weight + (m k).weight + (m l).weight ≤ 13" "by\n  intro m hv i j k l hij hjk hkl\n  let b : Board := ⟨m i, m j, m k, m l⟩\n  have hb : b.valid :=\n    ⟨hv j k l (ne_of_lt hjk) (ne_of_lt (lt_trans hjk hkl)) (ne_of_lt hkl),\n     hv i k l (ne_of_lt (lt_trans hij hjk)) (ne_of_lt (lt_trans (lt_trans hij hjk) hkl)) (ne_of_lt hkl),\n     hv i j l (ne_of_lt hij) (ne_of_lt (lt_trans (lt_trans hij hjk) hkl)) (ne_of_lt (lt_trans hjk hkl)),\n     hv i j k (ne_of_lt hij) (ne_of_lt (lt_trans hij hjk)) (ne_of_lt hjk)⟩\n  exact Facts.result.1 b hb"
checked_prop fiveDeletionBounds "∀ m : Fin 5 → Row, FiveRowValid m → FiveRowWeight m ≤ 16 ∧ (FiveRowWeight m = 16 → ∀ i, 3 ≤ (m i).weight)" "by\n  intro m hv\n  have h0 := fiveFourRowsBound m hv 1 2 3 4 (by decide) (by decide) (by decide)\n  have h1 := fiveFourRowsBound m hv 0 2 3 4 (by decide) (by decide) (by decide)\n  have h2 := fiveFourRowsBound m hv 0 1 3 4 (by decide) (by decide) (by decide)\n  have h3 := fiveFourRowsBound m hv 0 1 2 4 (by decide) (by decide) (by decide)\n  have h4 := fiveFourRowsBound m hv 0 1 2 3 (by decide) (by decide) (by decide)\n  constructor\n  · unfold FiveRowWeight\n    omega\n  · intro hw i\n    unfold FiveRowWeight at hw\n    have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := (by decide : ∀ j : Fin 5, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) i\n    rcases hi with rfl | rfl | rfl | rfl | rfl <;> omega"
#print axioms FiveRowValid
#print axioms FiveRowWeight
#print axioms fiveRowCandidate
#print axioms fiveRowWeightAsSum
#print axioms fiveFourRowsBound
#print axioms fiveDeletionBounds
