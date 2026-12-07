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

checked_prop diffs_mem_iff_marks "∀ (xs : List Nat), xs.Pairwise (· < ·) → ∀ d : Nat, d ∈ diffs xs ↔ ∃ a b : Nat, a ∈ xs ∧ b ∈ xs ∧ a < b ∧ d = b - a" "by\n  intro xs\n  induction xs with\n  | nil => simp [diffs]\n  | cons x xs ih =>\n    intro h d\n    obtain ⟨hx, ht⟩ := List.pairwise_cons.mp h\n    constructor\n    · intro hd\n      change d ∈ xs.map (fun y => y - x) ++ diffs xs at hd\n      rcases List.mem_append.mp hd with hd | hd\n      · obtain ⟨b, hb, he⟩ := List.mem_map.mp hd\n        exact ⟨x, b, List.mem_cons_self, List.mem_cons_of_mem _ hb, hx b hb, he.symm⟩\n      · obtain ⟨a,b,ha,hb,hab,he⟩ := (ih ht d).mp hd\n        exact ⟨a,b,List.mem_cons_of_mem _ ha,List.mem_cons_of_mem _ hb,hab,he⟩\n    · rintro ⟨a,b,ha,hb,hab,he⟩\n      change d ∈ xs.map (fun y => y - x) ++ diffs xs\n      apply List.mem_append.mpr\n      have hb' : b ∈ xs := by\n        rcases List.mem_cons.mp hb with rfl | hb\n        · rcases List.mem_cons.mp ha with rfl | ha\n          · omega\n          · have := hx a ha\n            omega\n        · exact hb\n      rcases List.mem_cons.mp ha with rfl | ha\n      · exact Or.inl (List.mem_map.mpr ⟨b,hb',he.symm⟩)\n      · exact Or.inr ((ih ht d).mpr ⟨a,b,ha,hb',hab,he⟩)"
#print axioms diffs_mem_iff_marks
