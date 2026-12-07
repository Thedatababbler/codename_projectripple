module
public meta import Lean
public import Ripple.S0.Snapshot
public import Facts
public import Mail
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


public noncomputable def FiveValid : (Fin 5 → Row) → Prop := fun m => ∀ i j k : Fin 5, i ≠ j → i ≠ k → j ≠ k → avoids (m i) (m j) (m k)

public noncomputable def FiveWeight : (Fin 5 → Row) → Nat := fun m => (m 0).weight + (m 1).weight + (m 2).weight + (m 3).weight + (m 4).weight

public theorem fiveIndexCases : ∀ i : Fin 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
  intro i
  have hi : i.val < 5 := i.isLt
  have h : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 := by omega
  rcases h with h | h | h | h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Fin.ext h))))

public theorem fiveFourBound : ∀ (m : Fin 5 → Row), FiveValid m → ∀ i j k l : Fin 5, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l → (m i).weight + (m j).weight + (m k).weight + (m l).weight ≤ 13 := by
  intro m hv i j k l hij hik hil hjk hjl hkl
  have hm : Board.valid ⟨m i, m j, m k, m l⟩ := ⟨hv j k l hjk hjl hkl, hv i k l hik hil hkl, hv i j l hij hil hjl, hv i j k hij hik hjk⟩
  exact Facts.result.1 _ hm

public theorem fiveDeletionBounds : ∀ m : Fin 5 → Row, FiveValid m → FiveWeight m ≤ 16 ∧ (FiveWeight m = 16 → ∀ i, 3 ≤ (m i).weight) := by
  intro m hv
  have h0 := fiveFourBound m hv 1 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h1 := fiveFourBound m hv 0 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h2 := fiveFourBound m hv 0 1 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h3 := fiveFourBound m hv 0 1 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h4 := fiveFourBound m hv 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  unfold FiveWeight
  constructor
  · omega
  · intro hw i
    rcases fiveIndexCases i with rfl | rfl | rfl | rfl | rfl <;> omega

public noncomputable def f54Valid : (Fin 5 → Row) → Prop := fun m => ∀ i j k : Fin 5, i ≠ j → i ≠ k → j ≠ k → avoids (m i) (m j) (m k)

public noncomputable def f54Weight : (Fin 5 → Row) → Nat := fun m => (m 0).weight + (m 1).weight + (m 2).weight + (m 3).weight + (m 4).weight

public noncomputable def f54Candidate : Fin 5 → Row := fun i => if i = 0 then ⟨true, true, true, true⟩ else if i = 1 then ⟨false, true, true, true⟩ else if i = 2 then ⟨true, false, true, true⟩ else if i = 3 then ⟨true, true, false, true⟩ else ⟨true, true, true, false⟩

public theorem f54Cases : ∀ i : Fin 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
  intro i
  have hi := i.isLt
  have h : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 := by omega
  rcases h with h | h | h | h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Fin.ext h))))

public theorem f54CandidateValid : f54Valid f54Candidate := by
  intro i j k
  rcases f54Cases i with hi | hi | hi | hi | hi <;> subst i <;>
    rcases f54Cases j with hj | hj | hj | hj | hj <;> subst j <;>
    rcases f54Cases k with hk | hk | hk | hk | hk <;> subst k <;>
    unfold avoids <;> decide

public theorem f54CandidateWeight : ∀ i, (f54Candidate i).weight = if i = 0 then 4 else 3 := by
  intro i
  rcases f54Cases i with h | h | h | h | h <;> subst i <;> decide

public theorem f54SingleFour : ∀ (m : Fin 5 → Row) (k : Fin 5), (∀ i, (m i).weight = if i = k then 4 else 3) → f54Weight m = 16 := by
  intro m k h
  unfold f54Weight
  rw [h 0, h 1, h 2, h 3, h 4]
  rcases f54Cases k with e | e | e | e | e <;> subst k <;> decide

-- The two pairs of definitions agree by kernel reduction.
example : FiveValid = f54Valid := rfl
example : FiveWeight = f54Weight := rfl

public theorem fiveByFourMaxWeight :
    (∀ m : Fin 5 → S0.Row, FiveValid m → FiveWeight m ≤ 16) ∧
    (∃ m : Fin 5 → S0.Row, FiveValid m ∧ FiveWeight m = 16) := by
  constructor
  · intro m hm
    exact (fiveDeletionBounds m hm).1
  · exact ⟨f54Candidate, f54CandidateValid, f54SingleFour f54Candidate 0 f54CandidateWeight⟩

#print axioms fiveByFourMaxWeight
#eval "fiveDeletionBounds"
trace_use fiveByFourMaxWeight fiveDeletionBounds
#eval "f54CandidateValid"
trace_use fiveByFourMaxWeight f54CandidateValid
#eval "f54CandidateWeight"
trace_use fiveByFourMaxWeight f54CandidateWeight
#eval "f54SingleFour"
trace_use fiveByFourMaxWeight f54SingleFour
#eval "Facts.result"
trace_use fiveByFourMaxWeight Facts.result
#eval "Mail.rows"
trace_use fiveByFourMaxWeight Mail.rows
