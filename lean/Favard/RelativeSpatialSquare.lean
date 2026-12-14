import Favard.RelativeSpatialGlobal
import Favard.RelativeBandsEnergy

/-! Relative square increment law of the angular energy on compact interior intervals. -/
noncomputable section
open MeasureTheory Set Filter FourierTransform
open scoped FourierTransform
namespace Favard

theorem relativeSpaceEnergy_plancherel (e : Bool) (l : ℕ) {z : ℝ} (hz : z ∈ Ioo 0 1) :
    (∫ u, relativeSpaceEnergy e l u z) = ∫ s, relativeSymbolEnergy e l z s := by
  cases e
  · let F := frozenTailDiff l z
    have hc : Continuous F := continuous_frozenTailDiff _ _
    have hs : HasCompactSupport F := HasCompactSupport.intro isCompact_Icc
      (fun u => frozenTailDiff_off_Icc (Ioo_subset_Icc_self hz))
    have h := (classicalFourier_energy (hc.integrable_of_hasCompactSupport hs) (hc.memLp_of_hasCompactSupport hs)).symm
    change (∫ u, relativeTail l z u^2) = ∫ s, ‖relativeSymbolDiff l s z‖^2
    calc
      _ = ∫ u, ‖F u‖^2 := by simp only [F, frozenTailDiff, Complex.norm_real, Real.norm_eq_abs, sq_abs, relativeTail]
      _ = _ := h.trans (integral_congr_ae (Eventually.of_forall fun s => by
        simp only [F, fourier_frozenTailDiff l (Ioo_subset_Icc_self hz), fourier_frozenTail,relativeSymbolDiff]))
  · exact frozenTailDiff_real_deriv_plancherel l hz

/-- Equation (2) in normalized slope coordinates. -/
theorem relative_square_increment_z {m b : ℕ} (hb : b ≤ m) {c d : ℝ}
    (hc : 1/3 < c) (hcd : c < d) (hd : d ≤ 1/2) :
    (∫ z in Icc c d, ((triangleKernel (m+b+1) z-triangleKernel (m+b) z)/triangleKernel m z)^2) ≤
      (relativeSpatialConstant c d (6*c-2)*(20*relativeBandConstant))*(9/16:ℝ)^b := by
  have hspace := relative_spatial_bound_interior m b hc hcd hd
  have hK : 0 ≤ relativeSpatialConstant c d (6*c-2) := by
    have h₁ : 0 < d-c := sub_pos.mpr hcd
    unfold relativeSpatialConstant
    positivity
  have he (e : Bool) : (∫ z in Icc c d, ∫ u, relativeSpaceEnergy e b u z) =
      ∫ z in c..d, ∫ s, relativeSymbolEnergy e b z s := by
    rw [intervalIntegral.integral_of_le hcd.le,← integral_Icc_eq_integral_Ioc]
    apply setIntegral_congr_fun measurableSet_Icc
    intro z hz
    exact relativeSpaceEnergy_plancherel e b ⟨by linarith [hz.1],by linarith [hz.2]⟩
  have hscale : kernelScale m*(4:ℝ)^b ≤ 1 := by
    have hpow : (4:ℝ)^b ≤ 4^m := pow_le_pow_right₀ (by norm_num) hb
    simpa [kernelScale] using mul_le_mul_of_nonneg_left hpow (kernelScale_pos m).le
  have h := relativeSymbolEnergy_weighted_integral_bound b (by linarith : 0≤c) hcd.le
    (by linarith : d≤1) (kernelScale_pos m).le hscale
  rw [he false,he true] at hspace
  exact hspace.trans ((mul_le_mul_of_nonneg_left h hK).trans_eq (mul_assoc _ _ _).symm)

end Favard
