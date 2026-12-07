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

checked_prop golomb_rec_mem "let D : List Nat → List Nat := List.rec [] (fun x xs ds => (xs.map (fun y => y - x)) ++ ds); ∀ (a : List Nat), a.Pairwise (· < ·) → ∀ d : Nat, d ∈ D a ↔ ∃ x y : Nat, x ∈ a ∧ y ∈ a ∧ x < y ∧ y - x = d" "by\n  let D : List Nat → List Nat := List.rec [] (fun x xs ds => (xs.map (fun y => y - x)) ++ ds)\n  change ∀ (a : List Nat), a.Pairwise (· < ·) → ∀ d : Nat, d ∈ D a ↔ _\n  intro a\n  induction a with\n  | nil => simp [D]\n  | cons z a ih =>\n    intro h d\n    obtain ⟨hz, ha⟩ := List.pairwise_cons.mp h\n    change d ∈ (a.map (fun y => y-z)) ++ D a ↔ _\n    rw [List.mem_append, List.mem_map, ih ha d]\n    constructor\n    · rintro (⟨y, hy, he⟩ | ⟨x, y, hx, hy, hxy, he⟩)\n      · exact ⟨z, y, List.mem_cons_self, List.mem_cons_of_mem _ hy, hz y hy, he⟩\n      · exact ⟨x, y, List.mem_cons_of_mem _ hx, List.mem_cons_of_mem _ hy, hxy, he⟩\n    · rintro ⟨x, y, hx, hy, hxy, he⟩\n      rcases List.mem_cons.mp hy with rfl | hy\n      · rcases List.mem_cons.mp hx with rfl | hx\n        · omega\n        · have := hz x hx\n          omega\n      · rcases List.mem_cons.mp hx with rfl | hx\n        · exact Or.inl ⟨y, hy, he⟩\n        · exact Or.inr ⟨x, y, hx, hy, hxy, he⟩"
#print axioms golomb_rec_mem
