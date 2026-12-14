import Favard.FinalReduction
import Favard.CertifiedAdjacentRates

/-! The compact exterior intervals in the full-angle proof. The only inputs
are rate majorants on each of the original slope pieces. -/
noncomputable section
open Set MeasureTheory
namespace Favard

/-- The coefficient in the Round 18 normalization of the actual angular average. -/
theorem round18_coefficient_formula :
    coefficient = 18/Real.pi * ∑' l : ℕ,
      (8:ℝ)⁻¹^l / (1+(16:ℝ)⁻¹^l/4)^(3/2:ℝ) := by
  unfold coefficient
  congr 1
  apply tsum_congr
  intro l
  unfold coeffTerm weight
  have hsq : (((1/4:ℝ)^l)^2) = ((16:ℝ)⁻¹)^l := by
    calc
      _ = (((1/4:ℝ)^2)^l) := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
      _ = _ := by norm_num
  have hscaled : ((1/4:ℝ)^l/2)^2 = (16:ℝ)⁻¹^l/4 := by
    rw [div_pow,hsq]
    norm_num
  rw [hscaled,show -(3:ℝ)/2=-(3/2:ℝ) by ring, Real.rpow_neg (by positivity), one_div]
  simp only [div_eq_mul_inv]

theorem exteriorRateBound_mono_interval {a b c d : ℝ} (ha : a ≤ c) (hb : d ≤ b)
    (h : exteriorRateBound a b) : exteriorRateBound c d :=
  patchRateBound_mono (Ioc_subset_Ioc ha hb) h

/-- The endpoints in the physical slope coordinate, checked against every
assigned interval of the original certificate cover in the shift coordinate. -/
theorem round17_exterior_endpoints :
    (normShift (1/2),normShift (14809/19751)) =
      (Cover.Band.first.assigned.1.val,Cover.Band.first.assigned.2.val) ∧
    (normShift (14809/19751),normShift (118511/157969)) =
      (Cover.Band.gapOne.assigned.1.val,Cover.Band.gapOne.assigned.2.val) ∧
    (normShift (118511/157969),normShift (45989/46171)) =
      (Cover.Band.middle.assigned.1.val,Cover.Band.middle.assigned.2.val) ∧
    (normShift (45989/46171),normShift (6899/6925)) =
      (Cover.Band.gapTwo.assigned.1.val,Cover.Band.gapTwo.assigned.2.val) ∧
    (normShift (6899/6925),normShift (27631/27665)) =
      (Cover.Band.third.assigned.1.val,Cover.Band.third.assigned.2.val) ∧
    (normShift (27631/27665),normShift (138221/138259)) =
      (Cover.Band.gapThree.assigned.1.val,Cover.Band.gapThree.assigned.2.val) ∧
    (normShift (138221/138259),normShift (12287/12289)) =
      (Cover.Band.flatOuter.assigned.1.val,Cover.Band.flatOuter.assigned.2.val) ∧
    (normShift (12287/12289),normShift 1) =
      (Cover.Band.flatInner.assigned.1.val,Cover.Band.flatInner.assigned.2.val) := by
  norm_num [normShift,Cover.Band.assigned,Cover.Band.bounds,Cover.Pt.val]

/-- Adjacent compact rate bounds, with the first interval clipped away from
the tiling endpoint, give the rate hypothesis of the full-angle reduction. -/
theorem exterior_rates_of_order_pieces
    (hFirst : ∀ c : ℝ, 1/2 < c → c ≤ 41/55 → exteriorRateBound c (14809/19751))
    (hDelay : exteriorRateBound (14809/19751) (118511/157969))
    (hMiddle : exteriorRateBound (118511/157969) (45989/46171))
    (hRefined₂ : exteriorRateBound (45989/46171) (6899/6925))
    (hThird : exteriorRateBound (6899/6925) (27631/27665))
    (hRefined₃ : exteriorRateBound (27631/27665) (138221/138259))
    (hBalanced : exteriorRateBound (138221/138259) 1) :
    ∀ c : ℝ, 1/2 < c → c < 1 → exteriorRateBound c 1 := by
  intro c hc _
  let a := min c (41/55)
  have ha : 1/2 < a := lt_min hc (by norm_num)
  have ha' : a ≤ 41/55 := min_le_right _ _
  have h₁ := exteriorRateBound_append (hFirst a ha ha') hDelay
  have h₂ := exteriorRateBound_append h₁ hMiddle
  have h₃ := exteriorRateBound_append h₂ hRefined₂
  have h₄ := exteriorRateBound_append h₃ hThird
  have h₅ := exteriorRateBound_append h₄ hRefined₃
  exact exteriorRateBound_mono_interval (min_le_left _ _) le_rfl
    (exteriorRateBound_append h₅ hBalanced)

/-- Equation (1) of both the order and coefficient statements follows from
the rate estimates on precisely the assigned compact pieces. -/
theorem full_results_of_order_pieces
    (hFirst : ∀ c : ℝ, 1/2 < c → c ≤ 41/55 → exteriorRateBound c (14809/19751))
    (hDelay : exteriorRateBound (14809/19751) (118511/157969))
    (hMiddle : exteriorRateBound (118511/157969) (45989/46171))
    (hRefined₂ : exteriorRateBound (45989/46171) (6899/6925))
    (hThird : exteriorRateBound (6899/6925) (27631/27665))
    (hRefined₃ : exteriorRateBound (27631/27665) (138221/138259))
    (hBalanced : exteriorRateBound (138221/138259) 1) :
    OrderStatement ∧ LimitStatement :=
  full_results_of_rates
    (exterior_rates_of_order_pieces hFirst hDelay hMiddle hRefined₂ hThird hRefined₃ hBalanced)

/-- Extend any certified initial prefix to the remaining adjacent slope intervals. -/
theorem full_results_of_certified_prefix {b : ℝ}
    (hPrefix : ∀ c : ℝ, 1/2 < c → exteriorRateBound c b)
    (hFirstTail : exteriorRateBound b (14809/19751))
    (hDelay : exteriorRateBound (14809/19751) (118511/157969))
    (hMiddle : exteriorRateBound (118511/157969) (45989/46171))
    (hRefined₂ : exteriorRateBound (45989/46171) (6899/6925))
    (hThird : exteriorRateBound (6899/6925) (27631/27665))
    (hRefined₃ : exteriorRateBound (27631/27665) (138221/138259))
    (hBalanced : exteriorRateBound (138221/138259) 1) :
    OrderStatement ∧ LimitStatement :=
  full_results_of_order_pieces
    (fun c hc _ => exteriorRateBound_append (hPrefix c hc) hFirstTail)
    hDelay hMiddle hRefined₂ hThird hRefined₃ hBalanced

/-- With the certified initial rates, the full compact rate hypothesis is
equivalent to the rate bounds on the remaining seven intervals. -/
theorem exterior_rates_iff_remaining_exterior_pieces :
    (∀ c : ℝ, 1/2 < c → c < 1 → exteriorRateBound c 1) ↔
    exteriorRateBound (821/1099) (14809/19751) ∧
    exteriorRateBound (14809/19751) (118511/157969) ∧
    exteriorRateBound (118511/157969) (45989/46171) ∧
    exteriorRateBound (45989/46171) (6899/6925) ∧
    exteriorRateBound (6899/6925) (27631/27665) ∧
    exteriorRateBound (27631/27665) (138221/138259) ∧
    exteriorRateBound (138221/138259) 1 := by
  constructor
  · intro h
    have hclip {a b : ℝ} (ha : 1/2 < a) (ha' : a < 1) (hb : b ≤ 1) : exteriorRateBound a b :=
      exteriorRateBound_mono_interval le_rfl hb (h a ha ha')
    exact ⟨hclip (by norm_num) (by norm_num) (by norm_num),
      hclip (by norm_num) (by norm_num) (by norm_num),
      hclip (by norm_num) (by norm_num) (by norm_num),
      hclip (by norm_num) (by norm_num) (by norm_num),
      hclip (by norm_num) (by norm_num) (by norm_num),
      hclip (by norm_num) (by norm_num) (by norm_num),
      h _ (by norm_num) (by norm_num)⟩
  · rintro ⟨hFirstTail,hDelay,hMiddle,hRefined₂,hThird,hRefined₃,hBalanced⟩
    exact exterior_rates_of_order_pieces
      (fun _ hc _ => exteriorRateBound_append (rate_certifiedPrefix hc) hFirstTail)
      hDelay hMiddle hRefined₂ hThird hRefined₃ hBalanced

/-- The certified initial rates through 821/1099 leave seven actual
compact rate inputs for the two full-angle results. -/
theorem full_results_of_remaining_exterior_pieces
    (hFirstTail : exteriorRateBound (821/1099) (14809/19751))
    (hDelay : exteriorRateBound (14809/19751) (118511/157969))
    (hMiddle : exteriorRateBound (118511/157969) (45989/46171))
    (hRefined₂ : exteriorRateBound (45989/46171) (6899/6925))
    (hThird : exteriorRateBound (6899/6925) (27631/27665))
    (hRefined₃ : exteriorRateBound (27631/27665) (138221/138259))
    (hBalanced : exteriorRateBound (138221/138259) 1) :
    OrderStatement ∧ LimitStatement :=
  full_results_of_rates (exterior_rates_iff_remaining_exterior_pieces.mpr
    ⟨hFirstTail,hDelay,hMiddle,hRefined₂,hThird,hRefined₃,hBalanced⟩)

end Favard
