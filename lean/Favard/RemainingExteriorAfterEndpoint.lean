import Favard.RemainingExteriorAfterFirst
import Favard.BalancedEndpointVerified
import Favard.Middle14Verified
import Favard.FirstMiddleVerified
import Favard.ThirdRightVerifiedPrefix
import Favard.ThirdRightCheapFirst
import Favard.ThirdRightCheapCheckedPrefix
import Favard.ThirdRightCheapCheckedSuffix

/-! Assemble the full-angle conclusions from the remaining third-band certificates. -/
namespace Favard

local instance : DecidableEq Cover.Pt := fun a b =>
  if hnum : a.num = b.num then
    if hden : a.den = b.den then
      isTrue (by cases a; cases b; simp_all)
    else isFalse (fun h => hden (congrArg Cover.Pt.den h))
  else isFalse (fun h => hnum (congrArg Cover.Pt.num h))

private def finalMiddleDualHole : Cover.Pt × Cover.Pt :=
  (⟨1069,720⟩, ⟨45989,30720⟩)

private theorem remainingMiddleDualHoles_eq :
    ((ordinaryDualHoles .middle).drop 3).filter
      (fun g => decide (g ∉ certifiedMiddleDualHoles)) = [finalMiddleDualHole] := by
  decide +kernel

private theorem rate_middle_tail_of_final_component
    (h : exteriorRateBound (1069/1091) (45989/46171))
    {g : Cover.Pt × Cover.Pt} (hg : g ∈ (ordinaryDualHoles .middle).drop 3)
    (hu : g ∉ certifiedMiddleDualHoles) :
    exteriorRateBound g.1.slope g.2.slope := by
  have hmem : g ∈ [finalMiddleDualHole] := by
    rw [← remainingMiddleDualHoles_eq]
    exact List.mem_filter.mpr ⟨hg, decide_eq_true hu⟩
  have hg' := List.mem_singleton.mp hmem
  subst g
  convert h using 1 <;> norm_num [finalMiddleDualHole, Cover.Pt.slope, Cover.Pt.val]

theorem full_results_of_remaining_exterior_certificates
    (hThirdRight : exteriorRateBound (69053/69187) (17269/17291))
    (hRefinedBefore : refinedSpatialInverseInput (331615/331937) (15353/15367))
    (hRefinedAfter : refinedSpatialInverseInput (2559/2561) (6911/6913)) :
    OrderStatement ∧ LimitStatement :=
  full_results_after_certified_first_band
    rate_middle_first_verified_remainder
    (fun _ hg hu => rate_middle_tail_of_final_component rate_middle_dual_hole14_actual hg hu)
    (exteriorRateBound_append
      (exteriorRateBound_append third_right_verified_prefix third_right_checked_regrid_prefix)
      (exteriorRateBound_append hThirdRight third_right_checked_regrid_suffix))
    hRefinedBefore hRefinedAfter
    BalancedSchedule.balancedEndpoint_rate_actual

end Favard
