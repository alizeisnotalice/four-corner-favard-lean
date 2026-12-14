import Favard.BalancedFlatRowRestriction

/-! One wider flat witness supplies the original outer flat rows. -/
namespace Favard.BalancedRows

open Favard.BalancedSchedule

def flatOuterWideRow : Row := ⟨262144,32,55,1800,0,0⟩

private def fitsOuterWideRow (r : Row) : Bool :=
  decide (r.R=262144 ∧ r.ppm=1800 ∧ 32≤r.a ∧ r.b≤55 ∧ r.a≤r.b)

private theorem outerRows_fit : outerRows.all fitsOuterWideRow = true := by
  decide +kernel

theorem outerFlatRemaining_of_wide (h : rawFlatRow flatOuterWideRow) : OuterFlatRemaining := by
  intro r hr _ _
  have ht := List.all_eq_true.mp outerRows_fit r hr
  obtain ⟨hR,hppm,hl,hh,hab⟩ : r.R=262144 ∧ r.ppm=1800 ∧ 32≤r.a ∧ r.b≤55 ∧ r.a≤r.b :=
    of_decide_eq_true ht
  exact rawFlatRow_of_subinterval (s:=flatOuterWideRow) hR hppm hl hh hab h

theorem endpointFlatInput_zone2_of_wide_arithmetic (h : rawFlatRow flatOuterWideRow) :
    EndpointFlatInput (138221/138259) (12287/12289) zone2 :=
  endpointFlatInput_zone2_of_arithmetic (outerFlatRemaining_of_wide h)

end Favard.BalancedRows
