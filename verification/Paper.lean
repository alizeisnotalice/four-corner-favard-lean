import Favard.Results

/- Two intermediate conclusions of the paper, exposed separately.
   All dependencies come from the pinned R39 source. -/
noncomputable section
open Favard Filter Topology Set MeasureTheory
namespace Favard.Paper

local instance : DecidableEq Cover.Pt := fun a b =>
  if hnum : a.num = b.num then
    if hden : a.den = b.den then
      isTrue (by cases a; cases b; simp_all)
    else isFalse (fun h => hden (congrArg Cover.Pt.den h))
  else isFalse (fun h => hnum (congrArg Cover.Pt.num h))

private theorem middleRest {g : Cover.Pt × Cover.Pt}
    (hg : g ∈ (ordinaryDualHoles .middle).drop 3)
    (hu : g ∉ certifiedMiddleDualHoles) :
    exteriorRateBound g.1.slope g.2.slope := by
  let last : Cover.Pt × Cover.Pt := (⟨1069,720⟩, ⟨45989,30720⟩)
  have onlyOne :
      ((ordinaryDualHoles .middle).drop 3).filter
        (fun h => decide (h ∉ certifiedMiddleDualHoles)) = [last] := by
    unfold last
    decide +kernel
  have hg' : g ∈ [last] := by
    rw [← onlyOne]
    exact List.mem_filter.mpr ⟨hg, decide_eq_true hu⟩
  have heq := List.mem_singleton.mp hg'
  subst g
  convert rate_middle_dual_hole14_actual using 1 <;>
    norm_num [last, Cover.Pt.slope, Cover.Pt.val]

theorem compactRates : ∀ c : ℝ, 1/2 < c → c < 1 → exteriorRateBound c 1 := by
  have ordinary := exteriorRateBound_append verifiedThirdOrdinaryLeft
    (exteriorRateBound_append thirdOrdinaryRate verifiedThirdOrdinaryRight)
  have before := refinedSpatialInverseInput.append verifiedThirdGapBeforeLeft
    verifiedThirdGapBeforeInterior
  have after := refinedSpatialInverseInput.append thirdGapAfterMoment verifiedThirdGapAfterRight
  exact exterior_rates_of_order_pieces
    (fun _ hc _ => rate_certifiedPrefixThrough_14809_19751 hc)
    laggedFirstGap_rate_actual
    (rate_middle_after_short_components
      (rate_middle_first_remainder_after_571_573 rate_middle_first_verified_remainder)
      (fun _ hg hu => middleRest hg hu))
    Power17J2Rate.exteriorRate
    (exteriorRateBound_append
      (exteriorRateBound_append certified_rate_rows579_584
        exteriorRateBound_thirdOrdinaryRows535_537_492_497)
      (exteriorRateBound_append
        (exteriorRateBound_append third_right_verified_prefix third_right_checked_regrid_prefix)
        (exteriorRateBound_append ordinary third_right_checked_regrid_suffix)))
    (exteriorRateBound_append refined_gap_three_extended_prefix_rate
      (exteriorRateBound_append
        (refinedChosen_exterior_of_spatial (by norm_num) (by norm_num) (by norm_num) before)
        (exteriorRateBound_append refined_gap_three_middle_extended_rate
          (exteriorRateBound_append
            (refinedChosen_exterior_of_spatial (by norm_num) (by norm_num) (by norm_num) after)
            refined_gap_three_extended_tail_rate))))
    BalancedSchedule.balancedEndpoint_rate_actual

theorem exterior : exteriorVanishing :=
  exterior_vanishing_of_rate_majorants compactRates

-- A second expression for the sets, projections and constant used in the article.
def C : ℕ → Set ℝ
  | 0 => Icc 0 1
  | n+1 => (fun x => x / 4) '' C n ∪ (fun x => x / 4 + 3 / 4) '' C n

def F (n : ℕ) : ℝ :=
  (∫ θ in (0:ℝ)..Real.pi,
     volume.real ((fun q : ℝ × ℝ => q.1 * Real.cos θ + q.2 * Real.sin θ) ''
       (C n ×ˢ C n))) / Real.pi

def K : ℝ := 18 / Real.pi * ∑' j : ℕ,
  (1/8:ℝ)^j / (1 + (1/16:ℝ)^j / 4)^((3:ℝ)/2)

theorem set_eq (n : ℕ) : C n = cantor n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [C, cantor, ih]; simp only [add_div]

theorem mean_eq : F = favardLength := by
  funext n
  unfold F favardLength angleLength projLength projected squares
  simp only [set_eq, mul_comm]

theorem main :
    Tendsto (fun n : ℕ => (n:ℝ) * F n / Real.log n) atTop (𝓝 K) ∧
    Asymptotics.IsEquivalent atTop F (fun n : ℕ => K * Real.log n / n) ∧
    (4.90166747677412907822 < K ∧ K < 4.90166747677412907823) ∧
    ∃ c B : ℝ, 0 < c ∧ c < B ∧ ∀ n : ℕ, 2 ≤ n →
      c * Real.log n / n ≤ F n ∧ F n ≤ B * Real.log n / n := by
  rw [mean_eq, show K = coefficient from coefficient_eq_paper_series.symm]
  exact ⟨favard_limit, favard_asymptotic, coefficient_decimal, favard_order⟩

#print axioms compactRates
#print axioms exterior
#print axioms main
end Favard.Paper
