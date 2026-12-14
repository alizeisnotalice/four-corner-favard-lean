import Favard.BalancedFlatRowRestriction

/-! Reuse uniform inner witnesses for their original parameter subintervals. -/
namespace Favard.BalancedRows

open Favard.BalancedSchedule

/-- The larger parameter intervals use one profile pair per interval. -/
def innerGroupedRows : List Row := [
  ⟨262144,6,8,330,0,0⟩, ⟨262144,8,10,330,0,0⟩,
  ⟨262144,12,16,330,0,0⟩, ⟨262144,16,20,330,0,0⟩,
  ⟨262144,20,28,330,0,0⟩, ⟨262144,28,32,330,0,0⟩]

private def isSubrow (r s : Row) : Bool :=
  decide (r.R=s.R ∧ r.ppm=s.ppm ∧ s.a≤r.a ∧ r.b≤s.b ∧ r.a≤r.b)

private def needsInnerCertificate (r : Row) : Bool :=
  decide (r ≠ firstFlatRow ∧ r ≠ flatRow31) && !(innerGroupedRows.any (isSubrow r))

def InnerFlatUngrouped : Prop :=
  ∀ r ∈ innerRows, needsInnerCertificate r = true → rawFlatRow r

theorem innerFlatUngrouped_count : (innerRows.filter needsInnerCertificate).length = 40 := by
  decide +kernel

theorem innerFlatRemaining_of_groups
    (hGroups : ∀ r ∈ innerGroupedRows, rawFlatRow r) (hRows : InnerFlatUngrouped) :
    InnerFlatRemaining := by
  intro r hr h0 h31
  cases h : innerGroupedRows.any (isSubrow r) with
  | false =>
    apply hRows r hr
    simp [needsInnerCertificate, h0, h31, h]
  | true =>
    obtain ⟨s,hs,ht⟩ := List.any_eq_true.mp h
    obtain ⟨hR,hppm,hl,hu,hab⟩ := of_decide_eq_true ht
    exact rawFlatRow_of_subinterval hR hppm hl hu hab (hGroups s hs)

theorem endpointFlatInput_zone1_of_groups
    (hGroups : ∀ r ∈ innerGroupedRows, rawFlatRow r) (hRows : InnerFlatUngrouped) :
    EndpointFlatInput (12287/12289) 1 zone1 :=
  endpointFlatInput_zone1_of_arithmetic (innerFlatRemaining_of_groups hGroups hRows)

end Favard.BalancedRows
