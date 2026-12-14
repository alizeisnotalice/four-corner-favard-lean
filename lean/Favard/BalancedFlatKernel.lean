import Favard.BalancedFlatData

/-! Executable array and integer tests for the balanced flat-law witnesses. -/

namespace Favard.BalancedRows

abbrev Digit := Fin 3 × Fin 3

def digitValue (i : Fin 3) : Int := (i.val : Int) - 1

def digitWeight (d : Digit) : Nat :=
  if d.1.val = 1 ∧ d.2.val = 1 then 6
  else if d.1.val + d.2.val = 2 then 2 else 5

def edgeIndex (k : Int) : Nat := if 0 ≤ k then k.toNat else (-1-k).toNat

def cell (R : Nat) (v : Nat → Nat) (j : Nat) : Nat := if j < R then v j else 0

def edge (R : Nat) (v : Nat → Nat) (k : Int) : Nat := cell R v (edgeIndex k)

def boxLeft (r : Row) (d : Digit) : Int :=
  3 * (r.R / 2 : Nat) * (digitValue d.1 + digitValue d.2) +
    min ((digitValue d.2-digitValue d.1)*r.a) ((digitValue d.2-digitValue d.1)*r.b)

def boxRight (r : Row) (d : Digit) : Int :=
  3 * (r.R / 2 : Nat) * (digitValue d.1 + digitValue d.2) +
    max ((digitValue d.2-digitValue d.1)*r.a) ((digitValue d.2-digitValue d.1)*r.b)

def minAt (v : Int → Nat) (i : Int) : Nat → Nat
  | 0 => v i
  | n+1 => min (minAt v i n) (v (i+(n+1:Nat)))

def maxAt (v : Int → Nat) (i : Int) : Nat → Nat
  | 0 => v i
  | n+1 => max (maxAt v i n) (v (i+(n+1:Nat)))

def lowerAt (r : Row) (v : Nat → Nat) (j : Nat) (d : Digit) : Nat :=
  minAt (edge r.R v) (4*(j:Int)+boxLeft r d) (boxRight r d + 3 - boxLeft r d).toNat

def upperAt (r : Row) (v : Nat → Nat) (j : Nat) (d : Digit) : Nat :=
  maxAt (edge r.R v) (4*(j:Int)+boxLeft r d) (boxRight r d + 3 - boxLeft r d).toNat

def digitList : List Digit :=
  [(0,0),(0,1),(0,2),(1,0),(1,1),(1,2),(2,0),(2,1),(2,2)]

/-- Exact unrounded numerator. Division by ten gives the spatial envelope. -/
def lowerNum (r : Row) (v : Nat → Nat) (j : Nat) :=
  (digitList.map (fun d => digitWeight d * lowerAt r v j d)).sum

def upperNum (r : Row) (v : Nat → Nat) (j : Nat) :=
  (digitList.map (fun d => digitWeight d * upperAt r v j d)).sum

def lowerNext (r : Row) (v : Nat → Nat) (j : Nat) : Nat := lowerNum r v j / 10

def upperNext (r : Row) (v : Nat → Nat) (j : Nat) : Nat := (upperNum r v j + 9) / 10

/-- Integer inequalities in the form used by the independent scalar replay. -/
def LowerChecked (r : Row) (v : Nat → Nat) : Prop :=
  v (r.R-1) = 0 ∧
    ∀ j < r.R, (8*j < 7*r.R → 0 < v j) ∧
      10*(1000000-r.ppm)*v j ≤ 1000000*lowerNum r v j

def UpperChecked (r : Row) (v : Nat → Nat) : Prop :=
  ∀ j < r.R, 0 < v j ∧ 1000000*upperNum r v j ≤ 10*(1000000+r.ppm)*v j

def ordinate (v : Array Nat) (j : Nat) := v[j]?.getD 0

def seed (r : Row) (upper : Bool) : Array Nat :=
  Array.ofFn fun j : Fin r.R =>
    if upper then 2^35 else (2^35*(r.R-1-j.val))/r.R

def iterateOnce (r : Row) (upper : Bool) (v : Array Nat) : Array Nat :=
  Array.ofFn fun j : Fin r.R =>
    if upper then upperNext r (ordinate v) j.val else lowerNext r (ordinate v) j.val

def iterateSteps (r : Row) (upper : Bool) : Nat → Array Nat → Array Nat
  | 0, v => v
  | n+1, v => iterateSteps r upper n (iterateOnce r upper v)

def witness (r : Row) (upper : Bool) : Array Nat :=
  iterateSteps r upper (if upper then r.upperSteps else r.lowerSteps) (seed r upper)

def allBelow (test : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => if test n then allBelow test n else false

theorem allBelow_iff {test : Nat → Bool} {n : Nat} :
    allBelow test n = true ↔ ∀ j < n, test j = true := by
  induction n with
  | zero => simp [allBelow]
  | succ n ih =>
    constructor
    · intro h j hj
      by_cases ht : test n = true
      · by_cases hj' : j = n
        · simpa [hj'] using ht
        · have hjlt := Nat.lt_of_not_ge (fun hge => hj' (Nat.le_antisymm (Nat.le_of_lt_succ hj) hge))
          exact ih.mp (by simpa [allBelow, ht] using h) _ hjlt
      · simp [allBelow, ht] at h
    · intro h
      have ht := h n (Nat.lt_succ_self _)
      simpa [allBelow, ht] using (ih.mpr fun j hj => h j (Nat.lt_trans hj (Nat.lt_succ_self _)))

def lowerTest (r : Row) (v : Nat → Nat) : Bool :=
  (v (r.R-1) == 0) && allBelow (fun j =>
    decide (8*j < 7*r.R → 0 < v j) &&
    decide (10*(1000000-r.ppm)*v j ≤ 1000000*lowerNum r v j)) r.R

def upperTest (r : Row) (v : Nat → Nat) : Bool :=
  allBelow (fun j => decide (0 < v j) &&
    decide (1000000*upperNum r v j ≤ 10*(1000000+r.ppm)*v j)) r.R

theorem lowerTest_iff (r : Row) (v : Nat → Nat) :
    lowerTest r v = true ↔ LowerChecked r v := by
  simp only [lowerTest, LowerChecked, Bool.and_eq_true, beq_iff_eq, allBelow_iff,
    decide_eq_true_eq]

theorem upperTest_iff (r : Row) (v : Nat → Nat) :
    upperTest r v = true ↔ UpperChecked r v := by
  simp only [upperTest, UpperChecked, allBelow_iff, Bool.and_eq_true, decide_eq_true_eq]

def replay (r : Row) : Bool :=
  lowerTest r (ordinate (witness r false)) && upperTest r (ordinate (witness r true))

end Favard.BalancedRows
