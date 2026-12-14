import Favard.SpectralBins
import Favard.RatioWindow

/-! The exponent in the angular density argument and the all-width spectral estimate.
Here the Fourier sum is over N consecutive unit bins, with arbitrary starting point. -/
noncomputable section
open Finset
namespace Favard

theorem pow_four_neg_exponent (j : ℕ) :
    ((4:ℝ)^j)^(-differenceExponent) = (3/8:ℝ)^j := by
  rw [Real.rpow_neg_eq_inv_rpow, ← inv_pow]
  simpa only [kernelScale, one_div] using kernelScale_rpow_exponent j

theorem digitFourier_bins_power (l N : ℕ) (hN : 0 < N) (a : ℝ) :
    (∑ i ∈ range N, unitSquareMax (digitFourier l) (a+i)) ≤
      (32/3)*(1+(2*Real.pi)^2)*N*(min (N:ℝ) (4^l))^(-differenceExponent) := by
  let j := min l (Nat.log 4 N)
  have hu : min (N:ℝ) (4^l) ≤ (4:ℝ)^(j+1) := by
    by_cases h : l ≤ Nat.log 4 N
    · dsimp [j]; rw [min_eq_left h]
      exact (min_le_right _ _).trans (pow_le_pow_right₀ (by norm_num) (by omega))
    · dsimp [j]; rw [min_eq_right (by omega : Nat.log 4 N ≤ l)]
      exact (min_le_left _ _).trans (by exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 4) N).le)
  have hp : 0 < min (N:ℝ) (4^l) := lt_min (by exact_mod_cast hN) (by positivity)
  have hsmall := Real.rpow_le_rpow_of_nonpos hp hu (neg_nonpos.mpr differenceExponent_pos.le)
  rw [pow_four_neg_exponent, pow_succ] at hsmall
  have h₁ := digitFourier_unit_bins_truncated l N hN a
  change _ ≤ 4*(1+(2*Real.pi)^2)*N*(3/8:ℝ)^j at h₁
  have h₂ := mul_le_mul_of_nonneg_left hsmall
    (show 0 ≤ (32/3)*(1+(2*Real.pi)^2)*(N:ℝ) by positivity)
  linarith only [h₁,h₂]

def densityExponent : ℝ := (3*differenceExponent-2)/(3*differenceExponent+2)

set_option maxRecDepth 4096 in
theorem densityExponent_gt : (1/34:ℝ) < densityExponent := by
  have hl : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hpow : (4:ℝ)^70 < (8/3:ℝ)^99 := by norm_num
  have h := Real.log_lt_log (by positivity) hpow
  rw [Real.log_pow,Real.log_pow] at h
  norm_num only [Nat.cast_ofNat] at h
  have hd : (70/99:ℝ) < differenceExponent := by
    unfold differenceExponent
    exact (lt_div_iff₀ hl).mpr (by linarith)
  unfold densityExponent
  apply (lt_div_iff₀ (by linarith : 0 < 3*differenceExponent+2)).mpr
  linarith

theorem fourier_gain_base : (16:ℝ)*(3/8)^3 = 27/32 := by norm_num

end Favard
