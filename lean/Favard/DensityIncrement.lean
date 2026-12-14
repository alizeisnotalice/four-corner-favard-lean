import Favard.FrozenTransform
import Favard.FrozenPlancherel
import Favard.SymbolEnergy
import Favard.DensityBalance
import Favard.RateSlope

/-! Strong angular variation estimate obtained by freezing the true finite
kernels, using Plancherel and balancing the two scales. -/
noncomputable section
open MeasureTheory Set
open scoped FourierTransform
namespace Favard

theorem frozenL1_decay {m l : ℕ} (hlm : l ≤ m) :
    kernelAverage m (fun a b => ∫ u, |frozenTail (l+1) (a/(a+b)) u - frozenTail l (a/(a+b)) u|)
      ≤ 2*Real.sqrt symbolEnergyConstant*Real.sqrt ((27/32:ℝ)^l) := by
  have h := kernelAverage_frozenTailDiff_L1_le m l
  have he (s : ℝ) : kernelAverage m (fun a b => ‖𝓕 (frozenTailDiff l (a/(a+b))) s‖^2) =
      kernelAverage m (fun a b => symbolEnergy l (a/(a+b)) s) := by
    unfold kernelAverage
    congr 1
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    have ha := kernelA_mem_Icc a
    have hb := kernelB_mem_Icc b
    have hp := kernelScale_pos m
    have hz : kernelA a/(kernelA a+kernelB b) ∈ Icc (0:ℝ) 1 := by
      constructor
      · exact div_nonneg (by linarith [ha.1]) (by linarith [ha.1,hb.1])
      · exact (div_le_one (by linarith [ha.1,hb.1])).mpr (by linarith [hb.1])
    dsimp only
    rw [fourier_frozenTailDiff l hz s, fourier_frozenTail, fourier_frozenTail]
    rfl
  simp_rw [he] at h
  refine h.trans ?_
  have hb := Real.sqrt_le_sqrt (integral_symbolEnergy_average_bound hlm)
  rw [Real.sqrt_mul symbolEnergyConstant_pos.le] at hb
  linarith only [hb]

def variationConstant : ℝ := 15/4 + (1/8)*Real.sqrt symbolEnergyConstant*(4:ℝ)^tailExponent

theorem variationConstant_pos : 0 < variationConstant := by unfold variationConstant; positivity

theorem kernelVariation_decay (k : ℕ) : (∫ z, kernelVariation k z) ≤
    variationConstant*(4:ℝ)^(-densityExponent*(k:ℝ)) := by
  let l := tailDepth k
  let m := k-l
  have h := tailDepth_double_le k
  have hlm : l ≤ m := by dsimp [m,l]; omega
  have hsum : m+l=k := by dsimp [m,l]; omega
  have hsplit := triangleKernel_increment_le_frozenTail m l
  rw [hsum] at hsplit
  have hscale : kernelScale m = (4:ℝ)^(-(m:ℝ)) := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, ← inv_pow, kernelScale, one_div]
  rw [hscale] at hsplit
  have h₁ := (density_losses k).1
  have h₂ := (density_losses k).2
  change (4:ℝ)^(-(m:ℝ))*(4:ℝ)^l ≤ _ at h₁
  change Real.sqrt ((27/32:ℝ)^l) ≤ _ at h₂
  unfold kernelVariation variationConstant
  linarith only [hsplit,h₁, frozenL1_decay hlm, mul_le_mul_of_nonneg_left h₂
    (Real.sqrt_nonneg symbolEnergyConstant)]

def densityRatio : ℝ := (4:ℝ)^(-densityExponent)

theorem densityRatio_mem : 0 < densityRatio ∧ densityRatio < 1 := by
  constructor
  · unfold densityRatio; positivity
  · exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith [densityExponent_gt])

theorem slopeVariation_decay (k : ℕ) :
    (∫ t in Ioc (1/2:ℝ) 1, |energyIncrement (k+1) t-energyIncrement k t|) ≤
      (4*variationConstant)*densityRatio^k := by
  rw [← intervalIntegral.integral_of_le (by norm_num : (1/2:ℝ) ≤ 1)]
  have h := (rate_step_slope k).trans (mul_le_mul_of_nonneg_left (kernelVariation_decay k)
    (by norm_num : (0:ℝ) ≤ 4))
  simpa only [densityRatio, Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 4), mul_assoc] using h

end Favard
