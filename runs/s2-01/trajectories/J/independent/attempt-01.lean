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

checked_def crowded12 "Board → Prop" "fun m => m.a.weight ≤ 2 ∨ m.b.weight ≤ 2 ∨ m.c.weight ≤ 2 ∨ m.d.weight ≤ 2 ∨ (Row.mk m.a.x m.b.x m.c.x m.d.x).weight ≤ 2 ∨ (Row.mk m.a.y m.b.y m.c.y m.d.y).weight ≤ 2 ∨ (Row.mk m.a.z m.b.z m.c.z m.d.z).weight ≤ 2 ∨ (Row.mk m.a.w m.b.w m.c.w m.d.w).weight ≤ 2"
checked_def enumBits12 "(Bool → Bool) → Bool" "fun f => f false && f true"
checked_def enumRows12 "(Row → Bool) → Bool" "fun f => enumBits12 (fun x => enumBits12 (fun y => enumBits12 (fun z => enumBits12 (fun w => f ⟨x, y, z, w⟩))))"
checked_prop enumRowsSound12 "∀ f : Row → Bool, enumRows12 f = true → ∀ r : Row, f r = true" "by\n  intro f h r\n  simp [enumRows12, enumBits12] at h\n  rcases r with ⟨x,y,z,w⟩\n  cases x <;> cases y <;> cases z <;> cases w <;> tauto"
checked_prop rowCap12 "∀ r : Row, r.weight ≤ 4" "by\n  rintro ⟨x,y,z,w⟩\n  cases x <;> cases y <;> cases z <;> cases w <;> decide"
checked_def rejectHeavy12 "Board → Bool" "fun m =>\n  letI : Decidable m.valid := by unfold Board.valid avoids; infer_instance\n  letI : Decidable (crowded12 m) := by unfold crowded12; infer_instance\n  decide (13 ≤ m.weight → m.valid → crowded12 m → False)"
checked_def scanA12 "Row → Bool" "fun a => enumRows12 (fun b => if 5 ≤ a.weight + b.weight then enumRows12 (fun c => if 9 ≤ a.weight + b.weight + c.weight then enumRows12 (fun d => rejectHeavy12 ⟨a,b,c,d⟩) else true) else true)"
checked_prop scanAComplete12 "∀ a : Row, scanA12 a = true" "by\n  rintro ⟨x,y,z,w⟩\n  cases x <;> cases y <;> cases z <;> cases w <;> decide"
checked_prop crowdedExtremum12 "(∀ m : Board, m.valid → crowded12 m → m.weight ≤ 12) ∧ ∃ m : Board, m.valid ∧ crowded12 m ∧ m.weight = 12" "by\n  constructor\n  · intro m hv hc\n    by_contra hn\n    have hw : 13 ≤ m.weight := by omega\n    have h5 : 5 ≤ m.a.weight + m.b.weight := by\n      have h1 := rowCap12 m.c\n      have h2 := rowCap12 m.d\n      unfold Board.weight at hw\n      omega\n    have h9 : 9 ≤ m.a.weight + m.b.weight + m.c.weight := by\n      have h1 := rowCap12 m.d\n      unfold Board.weight at hw\n      omega\n    have h := enumRowsSound12 _ (scanAComplete12 m.a) m.b\n    change (if 5 ≤ m.a.weight + m.b.weight then _ else true) = true at h\n    rw [if_pos h5] at h\n    have h' := enumRowsSound12 _ h m.c\n    change (if 9 ≤ m.a.weight + m.b.weight + m.c.weight then _ else true) = true at h'\n    rw [if_pos h9] at h'\n    have h'' := enumRowsSound12 _ h' m.d\n    change rejectHeavy12 (Board.mk m.a m.b m.c m.d) = true at h''\n    cases m\n    unfold rejectHeavy12 at h''\n    exact (of_decide_eq_true h'') hw hv hc\n  · refine ⟨⟨⟨false, false, true, true⟩, ⟨true, true, false, true⟩, ⟨true, true, true, false⟩, ⟨true, true, true, true⟩⟩, ?_⟩\n    unfold Board.valid avoids crowded12\n    decide"
#print axioms crowded12
#print axioms enumBits12
#print axioms enumRows12
#print axioms enumRowsSound12
#print axioms rowCap12
#print axioms rejectHeavy12
#print axioms scanA12
#print axioms scanAComplete12
#print axioms crowdedExtremum12
