import Check
import Ripple.S0.Snapshot
import Ripple.S0.Sender
open S0
submit_proof upperAt1 "∀ m : Board, m.valid → m.weight ≤ 13" "by\n  intro m h\n  change avoids m.b m.c m.d ∧ avoids m.a m.c m.d ∧ avoids m.a m.b m.d ∧ avoids m.a m.b m.c at h\n  rcases h with ⟨hbcd, hacd, habd, habc⟩\n  have h₁ := S0.rectangleUpper m.b m.c m.d hbcd\n  have h₂ := S0.rectangleUpper m.a m.c m.d hacd\n  have h₃ := S0.rectangleUpper m.a m.b m.d habd\n  have h₄ := S0.rectangleUpper m.a m.b m.c habc\n  change m.a.weight + m.b.weight + m.c.weight + m.d.weight ≤ 13\n  omega"
#print axioms upperAt1
inspect_bound upperAt1 13 certified1At13 resultAt1
inspect_bound upperAt1 14 certified1At14 resultAt1
inspect_bound upperAt1 15 certified1At15 resultAt1
uses_fact upperAt1 S0.rectangleUpper
