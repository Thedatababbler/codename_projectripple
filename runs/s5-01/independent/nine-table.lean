module
public import Std
public abbrev Hist := List (Nat × Nat × Nat)
@[expose] public def oldHist : List Hist := [[(4,0,1),(6,4,18),(7,4,3)],[(5,1,1),(6,4,19),(7,4,2)],[(5,2,1),(6,4,19),(7,4,2)],[(5,3,1),(6,3,1),(6,4,18),(7,4,2)],[(5,4,1),(6,2,1),(6,4,18),(7,4,2)],[(6,2,1),(6,3,2),(6,4,18),(7,5,1)],[(6,2,1),(6,4,20),(7,4,1)],[(6,3,1),(6,4,20),(7,3,1)],[(6,3,2),(6,4,19),(7,4,1)]]
@[expose] public def survivors : List Hist := [[(5,1,1),(6,4,19),(7,4,2)],[(5,2,1),(6,4,19),(7,4,2)],[(5,3,1),(6,3,1),(6,4,18),(7,4,2)],[(5,4,1),(6,2,1),(6,4,18),(7,4,2)],[(6,2,1),(6,4,20),(7,4,1)],[(6,3,1),(6,4,20),(7,3,1)],[(6,3,2),(6,4,19),(7,4,1)]]
@[expose] public def fits (h : Hist) : Bool := h.all (fun (d,x,_) => 5 ≤ d && x ≤ 4)
public theorem replayFinite : oldHist.filter fits = survivors := by decide
public theorem survivorCount : survivors.length = 7 := by decide
#print axioms replayFinite
#print axioms survivorCount

public def fourCount (h : Hist) : Nat :=
  (h.map (fun (_, x, n) => if x = 4 then n else 0)).sum
public def roundedCharge (h : Hist) : Nat :=
  (h.map (fun (_, x, n) => n * (x * (x-1) / 2) * ((x-2)/2))).sum
public theorem rejectOriginalNine : oldHist.filter (fun h => roundedCharge h ≤ 108) = [] := by decide
#print axioms rejectOriginalNine
public theorem pairCapacity (q : Nat) (h : 2*q ≤ 7) : q ≤ 3 := by omega
public theorem totalCapacity (q incidences : Nat) (h1 : 6*q = incidences) (h2 : incidences ≤ 36*3) : q ≤ 18 := by omega
public theorem rejectSeven : survivors.filter (fun h => fourCount h ≤ 18) = [] := by decide
#print axioms pairCapacity
#print axioms totalCapacity
#print axioms rejectSeven
