import Favard.KernelWeak
import Favard.RateContinuity

/-! Pull back the angular kernel variation to Lebesgue measure in the normalized
slope parameter. The inverse Jacobian is at most four on the basic band. -/
noncomputable section
open Set MeasureTheory Filter
namespace Favard

def kernelVariation (k : ℕ) (z : ℝ) := |triangleKernel (k+1) z - triangleKernel k z|

theorem continuous_kernelVariation (k : ℕ) : Continuous (kernelVariation k) :=
  ((continuous_triangleKernel (k+1)).sub (continuous_triangleKernel k)).abs

theorem integrable_kernelVariation (k : ℕ) : Integrable (kernelVariation k) := by
  have hi (n : ℕ) : Integrable (triangleKernel n) := by
    simpa only [one_mul] using integrable_triangleKernel_mul n (continuous_const (y := (1:ℝ)))
  exact ((hi (k+1)).sub (hi k)).abs

theorem rate_step_slope (k : ℕ) :
    (∫ t in (1/2:ℝ)..1, |energyIncrement (k+1) t - energyIncrement k t|) ≤
      4*(∫ z, kernelVariation k z) := by
  let f := fun t : ℝ => t/(1+t)
  let d := fun t : ℝ => 1/(1+t)^2
  have h₀ : uIcc (1/2:ℝ) 1 = Icc (1/2:ℝ) 1 := uIcc_of_le (by norm_num)
  have hp {t : ℝ} (ht : t ∈ uIcc (1/2:ℝ) 1) : 0 < 1+t := by
    rw [h₀] at ht; linarith [ht.1]
  have hd (t : ℝ) (ht : t ∈ uIcc (1/2:ℝ) 1) : HasDerivAt f (d t) t := by
    have h := (hasDerivAt_id t).div ((hasDerivAt_id t).const_add 1) (hp ht).ne'
    convert! h using 1
    dsimp [d]
    ring
  have hc : ContinuousOn d (uIcc (1/2:ℝ) 1) :=
    continuousOn_const.div ((continuous_const.add continuous_id).pow 2).continuousOn
      (fun t h => show (1+t)^2 ≠ 0 from pow_ne_zero 2 (hp h).ne')
  have hm := intervalIntegral.integral_comp_mul_deriv hd hc (continuous_kernelVariation k)
  have hmap : f (1/2) = 1/3 ∧ f 1 = 1/2 := by norm_num [f]
  rw [hmap.1, hmap.2] at hm
  have hc' : ContinuousOn (fun t => kernelVariation k (f t) * d t) (uIcc (1/2:ℝ) 1) :=
    ((continuous_kernelVariation k).comp_continuousOn (fun t ht => (hd t ht).continuousAt.continuousWithinAt)).mul hc
  have ha := (continuousOn_energyIncrement (k+1)).sub (continuousOn_energyIncrement k)
  calc
    _ ≤ ∫ t in (1/2:ℝ)..1, 4*(kernelVariation k (f t)*d t) := by
      apply intervalIntegral.integral_mono_on (by norm_num)
        (ha.abs.intervalIntegrable_of_Icc (by norm_num)) (hc'.intervalIntegrable.const_mul _)
      intro t ht
      simp only [Pi.sub_apply]
      rw [energyIncrement_eq_triangleKernel (k+1) ht.1 ht.2, energyIncrement_eq_triangleKernel k ht.1 ht.2]
      change kernelVariation k (f t) ≤ 4*(kernelVariation k (f t)*d t)
      have hlt : 1/4 ≤ d t := by
        apply (le_div_iff₀ (by nlinarith [ht.1] : (0:ℝ)<(1+t)^2)).mpr
        nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (by linarith [ht.1] : 0 ≤ 3+t)]
      have hpos : 0 ≤ kernelVariation k (f t) := abs_nonneg _
      linarith only [mul_le_mul_of_nonneg_left hlt hpos]
    _ ≤ _ := by
      rw [intervalIntegral.integral_const_mul]
      change 4*(∫ t in (1/2:ℝ)..1, (kernelVariation k ∘ f) t * d t) ≤ _
      rw [hm, intervalIntegral.integral_of_le (by norm_num)]
      exact mul_le_mul_of_nonneg_left (setIntegral_le_integral (integrable_kernelVariation k)
        (Eventually.of_forall (fun _ => abs_nonneg _))) (by norm_num)

end Favard
