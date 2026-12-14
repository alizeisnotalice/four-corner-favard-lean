import Favard.BalancedUpperVals

/-! The packed ordinates read by the verifier agree with the displayed arrays. -/
namespace Favard.BalancedRows

def knotPacking (r : UpperRow) : Prop :=
  r.ordinates.size = 97 ∧
    ∀ j < 97, r.knot j = r.ordinates[j]!

def packingOK (r : UpperRow) : Bool :=
  r.ordinates.size == 97 && (List.range 97).all (fun j => r.knot j == r.ordinates[j]!)

theorem packing_of_check (r : UpperRow) (h : packingOK r = true) : knotPacking r := by
  rw [packingOK, Bool.and_eq_true, beq_iff_eq] at h
  refine ⟨h.1, fun j hj => ?_⟩
  exact beq_iff_eq.mp (List.all_eq_true.mp h.2 j (List.mem_range.mpr hj))

theorem packing144_checked : knotPacking row144 := packing_of_check _ (by decide)
theorem packing120_checked : knotPacking row120 := packing_of_check _ (by decide)
theorem packing72_checked : knotPacking row72 := packing_of_check _ (by decide)

#print axioms packing144_checked
#print axioms packing120_checked
#print axioms packing72_checked

def knotPositive (r : UpperRow) : Prop := ∀ j < 97, 1 ≤ r.knot j

def knotPositiveOK (r : UpperRow) : Bool :=
  (List.range 97).all fun j => decide (1 ≤ r.knot j)

theorem knotPositive_of_check (r : UpperRow) (h : knotPositiveOK r = true) :
    knotPositive r :=
  fun j hj => of_decide_eq_true (List.all_eq_true.mp h j (List.mem_range.mpr hj))

theorem positive144_checked : knotPositive row144 := knotPositive_of_check _ (by decide)
theorem positive120_checked : knotPositive row120 := knotPositive_of_check _ (by decide)
theorem positive72_checked : knotPositive row72 := knotPositive_of_check _ (by decide)

end Favard.BalancedRows
