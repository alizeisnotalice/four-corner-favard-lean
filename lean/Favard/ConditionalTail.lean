import Favard.DensityIncrement

/-! Conditional triangle increments with the absolute value inside the average
over the four revealed binary prefixes. The slope integral uses Lebesgue measure. -/
noncomputable section
open MeasureTheory Set Finset Filter
namespace Favard

/-- Conditional expectation of the normalized triangle after the depth-`m`
prefixes give translated differences `a,b`. -/
def conditionalTail (m l : ℕ) (a b z : ℝ) : ℝ :=
  (kernelScale m)⁻¹ * frozenTail l z ((a-(a+b)*z)/kernelScale m)

/-- Explicit expectation over the two independent pairs of binary suffixes. -/
theorem conditionalTail_eq_suffix_average (m l : ℕ) (a b z : ℝ) :
    conditionalTail m l a b z = (kernelScale l)^2 *
      ∑ v : DifferenceWord l, ∑ w : DifferenceWord l, scaledTent ((4:ℝ)^(m+l))
        ((a+kernelScale m*differencePrefix v) -
         ((a+kernelScale m*differencePrefix v)+(b-kernelScale m*differencePrefix w))*z) := by
  have hr : kernelScale m = ((4:ℝ)^m)⁻¹ := by simp [kernelScale]
  unfold conditionalTail frozenTail
  rw [mul_left_comm]
  congr 1
  simp only [mul_sum]
  apply sum_congr rfl; intro v _
  apply sum_congr rfl; intro w _
  rw [scaledTent, scaledTent, hr, inv_inv, pow_add, mul_assoc]
  congr 1
  congr 1
  congr 1
  field_simp
  ring

theorem kernelAverage_conditionalTail (m l : ℕ) (z : ℝ) :
    kernelAverage m (fun a b => conditionalTail m l a b z) = 4*triangleKernel (m+l) z := by
  rw [triangleKernel_frozenTail_split]
  simp only [kernelAverage, conditionalTail, ← mul_sum]
  ring

/-- The absolute conditional expectation is taken separately for each parent. -/
def conditionalTailVariation (m l : ℕ) (z : ℝ) : ℝ :=
  kernelAverage m (fun a b => |conditionalTail m (l+1) a b z - conditionalTail m l a b z|)

theorem conditionalTailVariation_nonneg (m l : ℕ) (z : ℝ) : 0 ≤ conditionalTailVariation m l z := by
  unfold conditionalTailVariation kernelAverage
  positivity

theorem continuous_conditionalTailVariation (m l : ℕ) : Continuous (conditionalTailVariation m l) := by
  unfold conditionalTailVariation kernelAverage conditionalTail frozenTail scaledTent tent
  fun_prop

private theorem admissible_parent {m : ℕ} (v w : DifferenceWord m) :
    4 ≤ kernelA v + kernelB w ∧ kernelA v/(kernelA v+kernelB w) ∈ Set.Icc (0:ℝ) 1 :=
  ⟨by linarith [(kernelA_mem_Icc v).1, (kernelB_mem_Icc w).1, kernelScale_pos m],
    Set.Icc_subset_Icc (by norm_num) (by norm_num) (prefixRatio_mem_middleThird v w)⟩

private theorem integrable_conditionalTail {m : ℕ} (l : ℕ) (v w : DifferenceWord m) :
    Integrable (conditionalTail m l (kernelA v) (kernelB w)) := by
  change Integrable (fun z => conditionalTail m l (kernelA v) (kernelB w) z)
  simp_rw [conditionalTail_eq_suffix_average]
  apply Integrable.const_mul
  apply integrable_finsetSum; intro p _
  apply integrable_finsetSum; intro t _
  let A := kernelA v + kernelScale m*differencePrefix p
  let B := kernelB w - kernelScale m*differencePrefix t
  let T := (4:ℝ)^(m+l)
  have hT : 0 < T := by dsimp only [T]; positivity
  have hr : 0 < kernelScale m := kernelScale_pos m
  have hs : 0 < kernelScale l := kernelScale_pos l
  have hA : 2 ≤ A := by
    dsimp only [A]
    linarith [(kernelA_mem_Icc v).1, mul_le_mul_of_nonneg_left (differencePrefix_bounds p).1 hr.le,
      mul_nonneg hr.le hs.le]
  have hB : 2 ≤ B := by
    dsimp only [B]
    linarith [(kernelB_mem_Icc w).1, mul_le_mul_of_nonneg_left (differencePrefix_bounds t).2 hr.le,
      mul_nonneg hr.le hs.le]
  have hq : 0 < A+B := by linarith
  have hc : Continuous (fun z : ℝ => scaledTent T (A-(A+B)*z)) := by unfold scaledTent tent; fun_prop
  apply hc.integrable_of_hasCompactSupport
  apply HasCompactSupport.intro (isCompact_Icc (a := (A-1/T)/(A+B)) (b := (A+1/T)/(A+B)))
  intro z hz
  have hx : 1 ≤ |T*(A-(A+B)*z)| := by
    rw [abs_mul, abs_of_pos hT, mul_comm, ← div_le_iff₀ hT]
    apply le_of_not_ge
    intro h
    have h' := abs_le.mp h
    exact hz ⟨(div_le_iff₀ hq).mpr (by linarith [mul_comm z (A+B)]),
      (le_div_iff₀ hq).mpr (by linarith [mul_comm z (A+B)] )⟩
  unfold scaledTent tent
  rw [max_eq_right (sub_nonpos.mpr hx), mul_zero]

theorem integrable_conditionalTailVariation (m l : ℕ) : Integrable (conditionalTailVariation m l) := by
  unfold conditionalTailVariation kernelAverage
  exact (integrable_finsetSum _ (fun v _ => integrable_finsetSum _ (fun w _ =>
    ((integrable_conditionalTail (l+1) v w).sub' (integrable_conditionalTail l v w)).abs))).const_mul _

private theorem conditional_pullback (F : ℝ → ℝ) (a : ℝ) {q r : ℝ} (hq : 0 < q) (hr : 0 < r) :
    (∫ z, r⁻¹ * F ((a-q*z)/r)) = q⁻¹ * (∫ u, F u) := by
  have he (z : ℝ) : r⁻¹ * F ((a-q*z)/r) = 4*((1/(4*r))*F ((a-q*z)/r)) := by ring
  simp_rw [he]
  rw [integral_const_mul, integral_parent_pullback _ _ hq hr]
  ring

private theorem conditional_parent_cost (m l : ℕ) (v w : DifferenceWord m) :
    (∫ z, |conditionalTail m (l+1) (kernelA v) (kernelB w) z -
      conditionalTail m l (kernelA v) (kernelB w) z|) ≤
      15*kernelScale m*(4:ℝ)^l + (1/4:ℝ)*(∫ u,
        |frozenTail (l+1) (kernelA v/(kernelA v+kernelB w)) u -
          frozenTail l (kernelA v/(kernelA v+kernelB w)) u|) := by
  let a := kernelA v
  let b := kernelB w
  let q := a+b
  let z₀ := a/q
  let r := kernelScale m
  let u (z : ℝ) := (a-q*z)/r
  let H (n : ℕ) := conditionalTail m n a b
  let P (n : ℕ) (z : ℝ) := r⁻¹ * frozenTail n z₀ (u z)
  have hr : 0 < r := kernelScale_pos m
  have hr' : r ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hq : 4 ≤ q := (admissible_parent v w).1
  have hq' : 0 < q := by linarith
  have hq'' : q⁻¹ ≤ 1/4 := by rw [← one_div]; exact one_div_le_one_div_of_le (by norm_num) hq
  have hz₀ : z₀ ∈ Set.Icc (0:ℝ) 1 := (admissible_parent v w).2
  have hH (n) : Integrable (H n) := integrable_conditionalTail _ v w
  have hP (n) : Integrable (P n) := by
    have hi : Integrable (frozenTail n z₀) := (continuous_frozenTail_space n z₀).integrable_of_hasCompactSupport
      (HasCompactSupport.intro (isCompact_Icc (a := (-2:ℝ)) (b := 2)) (fun x hx => frozenTail_off_Icc hz₀ hx))
    have he (z : ℝ) : P n z = 4*((1/(4*r))*frozenTail n z₀ ((a-q*z)/r)) := by dsimp only [P,u]; ring
    change Integrable (fun z => P n z)
    simp_rw [he]
    exact (integrable_parent_pullback hi a hq' hr).const_mul _
  have hfreeze (n : ℕ) : (∫ z, |H n z - P n z|) ≤ 3*r*(4:ℝ)^n := by
    let F (x : ℝ) := |frozenTail n (z₀-r*x/q) x - frozenTail n z₀ x|
    have he (z : ℝ) : |H n z - P n z| = r⁻¹*F ((a-q*z)/r) := by
      have hx : z₀-r*((a-q*z)/r)/q = z := by dsimp only [z₀]; field_simp; ring
      dsimp only [H,P,u,F,conditionalTail]
      rw [hx, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hr)]
    simp_rw [he]
    rw [conditional_pullback F a hq' hr]
    apply (mul_le_mul hq'' (frozenTail_freeze_parent n hr.le hr' hq hz₀)
      (integral_nonneg (fun _ => abs_nonneg _)) (by norm_num)).trans_eq
    ring
  have he (z : ℝ) : |P (l+1) z-P l z| = r⁻¹ *
      |frozenTail (l+1) z₀ ((a-q*z)/r) - frozenTail l z₀ ((a-q*z)/r)| := by
    dsimp only [P,u]
    rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hr)]
  have hdiff : (∫ z, |P (l+1) z-P l z|) ≤ (1/4:ℝ) *
      (∫ x, |frozenTail (l+1) z₀ x - frozenTail l z₀ x|) := by
    simp_rw [he]
    rw [conditional_pullback (fun x => |frozenTail (l+1) z₀ x - frozenTail l z₀ x|) a hq' hr]
    exact mul_le_mul_of_nonneg_right hq'' (integral_nonneg (fun _ => abs_nonneg _))
  have hpt z : |H (l+1) z-H l z| ≤ |H (l+1) z-P (l+1) z| + |P (l+1) z-P l z| + |H l z-P l z| := by
    calc
      _ = |((H (l+1) z-P (l+1) z)+(P (l+1) z-P l z))+(P l z-H l z)| := by ring_nf
      _ ≤ _ := by apply (abs_add_le _ _).trans; rw [abs_sub_comm (P l z)]; gcongr; exact abs_add_le _ _
  have hA := ((hH (l+1)).sub' (hP (l+1))).abs
  have hB := ((hP (l+1)).sub' (hP l)).abs
  have hC := ((hH l).sub' (hP l)).abs
  have hAB : Integrable (fun z => |H (l+1) z-P (l+1) z| + |P (l+1) z-P l z|) := hA.add hB
  have h := integral_mono (((hH (l+1)).sub' (hH l)).abs) (hAB.add hC) hpt
  change _ ≤ ∫ z, |H (l+1) z-P (l+1) z| + |P (l+1) z-P l z| + |H l z-P l z| at h
  rw [integral_add hAB hC, integral_add hA hB] at h
  apply h.trans
  have h₁ := hfreeze (l+1)
  rw [pow_succ] at h₁
  change _ ≤ 15*r*(4:ℝ)^l + (1/4:ℝ)*(∫ x, |frozenTail (l+1) z₀ x - frozenTail l z₀ x|)
  linarith only [h₁, hfreeze l, hdiff]

/-- Whole-line angular estimate with a prefixwise absolute conditional increment. -/
theorem conditionalTailVariation_angular {m l : ℕ} (hlm : l ≤ m) :
    (∫ z, conditionalTailVariation m l z) ≤ 15*kernelScale m*(4:ℝ)^l +
      (1/2:ℝ)*Real.sqrt symbolEnergyConstant*Real.sqrt ((27/32:ℝ)^l) := by
  let F (a b : ℝ) := ∫ u, |frozenTail (l+1) (a/(a+b)) u - frozenTail l (a/(a+b)) u|
  let D (v w : DifferenceWord m) (z : ℝ) := |conditionalTail m (l+1) (kernelA v) (kernelB w) z -
      conditionalTail m l (kernelA v) (kernelB w) z|
  have hi (v w) : Integrable (D v w) :=
    ((integrable_conditionalTail (l+1) v w).sub' (integrable_conditionalTail l v w)).abs
  have hh (a : ℝ) : kernelAverage m (fun _ _ => a) = a := by
    have h := congrArg (fun x => x*a) (kernelAverage_one m)
    simpa only [kernelAverage, mul_assoc, sum_mul, one_mul] using h
  change (∫ z, (kernelScale m)^2*∑ v, ∑ w, D v w z) ≤ _
  rw [integral_const_mul, integral_finsetSum _ (fun v _ => integrable_finsetSum _ (fun w _ => hi v w))]
  simp_rw [integral_finsetSum _ (fun w _ => hi _ w)]
  calc
    _ ≤ kernelAverage m (fun a b => 15*kernelScale m*(4:ℝ)^l + (1/4:ℝ)*F a b) :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun v _ => sum_le_sum fun w _ => conditional_parent_cost m l v w)
        (sq_nonneg _)
    _ = kernelAverage m (fun _ _ => 15*kernelScale m*(4:ℝ)^l) + (1/4:ℝ)*kernelAverage m F := by
      simp only [kernelAverage, sum_add_distrib, mul_add, ← mul_sum]
      ring
    _ ≤ _ := by rw [hh]; linarith only [frozenL1_decay hlm]

private theorem slope_pullback_nonneg {G : ℝ → ℝ} (hcG : Continuous G) (hiG : Integrable G)
    (hG : ∀ z, 0 ≤ G z) :
    (∫ t in (1/2:ℝ)..1, G (t/(1+t))) ≤ 4*(∫ z, G z) := by
  let f := fun t : ℝ => t/(1+t)
  let d := fun t : ℝ => 1/(1+t)^2
  have hp {t : ℝ} (ht : t ∈ Set.uIcc (1/2:ℝ) 1) : 0 < 1+t := by
    rw [uIcc_of_le (by norm_num : (1/2:ℝ) ≤ 1)] at ht; linarith [ht.1]
  have hd (t : ℝ) (ht : t ∈ Set.uIcc (1/2:ℝ) 1) : HasDerivAt f (d t) t := by
    have h := (hasDerivAt_id t).div ((hasDerivAt_id t).const_add 1) (hp ht).ne'
    convert! h using 1
    dsimp [d]
    ring
  have hc : ContinuousOn d (Set.uIcc (1/2:ℝ) 1) :=
    continuousOn_const.div ((continuous_const.add continuous_id).pow 2).continuousOn
      (fun t h => show (1+t)^2 ≠ 0 from pow_ne_zero 2 (hp h).ne')
  have hm := intervalIntegral.integral_comp_mul_deriv hd hc hcG
  have hmap : f (1/2) = 1/3 ∧ f 1 = 1/2 := by norm_num [f]
  rw [hmap.1, hmap.2] at hm
  have hgf : ContinuousOn (fun t => G (f t)) (Set.uIcc (1/2:ℝ) 1) :=
    hcG.comp_continuousOn (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
  calc
    _ ≤ ∫ t in (1/2:ℝ)..1, 4*(G (f t)*d t) := by
      apply intervalIntegral.integral_mono_on (by norm_num)
        hgf.intervalIntegrable ((hgf.mul hc).intervalIntegrable.const_mul _)
      intro t ht
      have hlt : 1/4 ≤ d t := by
        apply (le_div_iff₀ (by nlinarith [ht.1] : (0:ℝ)<(1+t)^2)).mpr
        nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (by linarith [ht.1] : 0 ≤ 3+t)]
      change G (f t) ≤ 4*(G (f t)*d t)
      linarith only [mul_le_mul_of_nonneg_left hlt (hG (f t))]
    _ ≤ _ := by
      rw [intervalIntegral.integral_const_mul]
      change 4*(∫ t in (1/2:ℝ)..1, (G ∘ f) t * d t) ≤ _
      rw [hm, intervalIntegral.integral_of_le (by norm_num)]
      exact mul_le_mul_of_nonneg_left (setIntegral_le_integral hiG (Eventually.of_forall hG)) (by norm_num)

/-- The conditional estimate (2) in ordinary slope measure. The absolute
value in `conditionalTailVariation` precedes the outer four-prefix average. -/
theorem conditionalTailVariation_slope {m l : ℕ} (hlm : l ≤ m) :
    (∫ t in Set.Ioc (1/2:ℝ) 1, conditionalTailVariation m l (t/(1+t))) ≤
      60*kernelScale m*(4:ℝ)^l + 2*Real.sqrt symbolEnergyConstant*Real.sqrt ((27/32:ℝ)^l) := by
  rw [← intervalIntegral.integral_of_le (by norm_num : (1/2:ℝ) ≤ 1)]
  apply (slope_pullback_nonneg (continuous_conditionalTailVariation m l)
    (integrable_conditionalTailVariation m l) (conditionalTailVariation_nonneg m l)).trans
  linarith only [conditionalTailVariation_angular hlm]

/-- Source exponents in (2), with `tailExponent = (3*differenceExponent-2)/2`. -/
theorem conditionalTailVariation_slope_rpow {m l : ℕ} (hlm : l ≤ m) :
    (∫ t in Set.Ioc (1/2:ℝ) 1, conditionalTailVariation m l (t/(1+t))) ≤
      60*(4:ℝ)^((l:ℝ)-(m:ℝ)) + 2*Real.sqrt symbolEnergyConstant*(4:ℝ)^(-tailExponent*(l:ℝ)) := by
  have h := conditionalTailVariation_slope hlm
  have hscale : kernelScale m = (4:ℝ)^(-(m:ℝ)) := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, ← inv_pow, kernelScale, one_div]
  have hfreeze : kernelScale m * (4:ℝ)^l = (4:ℝ)^((l:ℝ)-(m:ℝ)) := by
    rw [hscale, ← Real.rpow_natCast 4 l, ← Real.rpow_add (by norm_num : (0:ℝ)<4)]
    congr 1; ring
  have hgain : (27/32:ℝ)^l = ((4:ℝ)^(-tailExponent*(l:ℝ)))^2 := by
    rw [gain_eq_four_rpow, ← Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤4),
      ← Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤4)]
    congr 1; push_cast; ring
  rw [mul_assoc 60, hfreeze, hgain, Real.sqrt_sq (by positivity)] at h
  exact h

end Favard
