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

checked_prop positive_diff_injective_iff_no_occupied_translate "∀ P : Nat → Prop, (∀ a b c e : Nat, P a → P b → P c → P e → a < b → c < e → b - a = e - c → a = c ∧ b = e) ↔ (∀ a c d : Nat, a < c → 0 < d → P a → P (a + d) → P c → P (c + d) → False)" "by\n  intro P\n  constructor\n  · intro h a c d hac hd ha hb hc he\n    have h' := h a (a+d) c (c+d) ha hb hc he (by omega) (by omega) (by omega)\n    omega\n  · intro h a b c e ha hb hc he hab hce hdiff\n    rcases Nat.lt_trichotomy a c with hac | hac | hca\n    · exfalso\n      have hb' : P (a + (b-a)) := by\n        have q : a + (b-a) = b := by omega\n        rw [q]\n        exact hb\n      have he' : P (c + (b-a)) := by\n        have q : c + (b-a) = e := by omega\n        rw [q]\n        exact he\n      exact h a c (b-a) hac (by omega) ha hb' hc he'\n    · exact ⟨hac, by omega⟩\n    · exfalso\n      have hb' : P (a + (b-a)) := by\n        have q : a + (b-a) = b := by omega\n        rw [q]\n        exact hb\n      have he' : P (c + (b-a)) := by\n        have q : c + (b-a) = e := by omega\n        rw [q]\n        exact he\n      exact h c a (b-a) hca (by omega) hc he' ha hb'"
#print axioms positive_diff_injective_iff_no_occupied_translate
