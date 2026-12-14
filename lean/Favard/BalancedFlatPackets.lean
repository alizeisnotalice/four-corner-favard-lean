import Favard.BalancedFlatKernel

/-! Kernel-computable windows for exact flat-law step profiles. -/
namespace Favard.BalancedRows

/-- The packed word at index `j / 64` holds consecutive unsigned 40-bit
ordinates, with the first ordinate in the least significant bits. -/
def packetOrdinate (word : Nat → Nat) (j : Nat) : Nat :=
  (word (j / 64) >>> (40 * (j % 64))) % 2^40

theorem packetOrdinate_lt (word : Nat → Nat) (j : Nat) : packetOrdinate word j < 2^40 :=
  Nat.mod_lt _ (by decide)

def lowerCellOK (r : Row) (v : Nat → Nat) (j : Nat) : Bool :=
  decide (8*j < 7*r.R → 0 < v j) &&
  decide (10*(1000000-r.ppm)*v j ≤ 1000000*lowerNum r v j)

def upperCellOK (r : Row) (v : Nat → Nat) (j : Nat) : Bool :=
  decide (0 < v j) &&
  decide (1000000*upperNum r v j ≤ 10*(1000000+r.ppm)*v j)

def CheckedRange (test : Nat → Bool) (start count : Nat) : Prop :=
  ∀ j < count, test (start+j) = true

def rangeOK (test : Nat → Bool) (start count : Nat) : Bool :=
  allBelow (fun j => test (start+j)) count

theorem checkedRange_of_check (test : Nat → Bool) (start count : Nat)
    (h : rangeOK test start count = true) : CheckedRange test start count :=
  allBelow_iff.mp h

theorem checkedRange_join {test : Nat → Bool} {start n m : Nat}
    (ha : CheckedRange test start n) (hb : CheckedRange test (start+n) m) :
    CheckedRange test start (n+m) := by
  intro j hj
  by_cases h : j < n
  · exact ha j h
  · simpa only [Nat.add_assoc, Nat.add_sub_of_le (Nat.le_of_not_gt h)] using
      hb (j-n) (by omega)

theorem lowerChecked_of_range {r : Row} {v : Nat → Nat}
    (hz : v (r.R-1) = 0) (h : CheckedRange (lowerCellOK r v) 0 r.R) :
    LowerChecked r v := by
  refine ⟨hz, fun j hj => ?_⟩
  have ht := h j hj
  simp only [Nat.zero_add, lowerCellOK, Bool.and_eq_true, decide_eq_true_eq] at ht
  exact ht

theorem upperChecked_of_range {r : Row} {v : Nat → Nat}
    (h : CheckedRange (upperCellOK r v) 0 r.R) : UpperChecked r v := by
  intro j hj
  simpa only [Nat.zero_add, upperCellOK, Bool.and_eq_true, decide_eq_true_eq] using h j hj

end Favard.BalancedRows
