import Favard.TriplePatternsIntegral

/-! Size of the actual residual chart for bounded terminal depth. -/
noncomputable section
open MeasureTheory Set Filter
namespace Favard.TriplePatterns
open TripleGeometry

theorem bandTest_zero_or_one (G : Set ℝ) (a : ℝ × ℝ × ℝ × ℝ) :
    bandTest G a = 0 ∨ bandTest G a = 1 := by
  by_cases h : a.1 ∈ G
  · simpa [bandTest,h] using indicatorTest_cases a
  · simp [bandTest,h]

theorem residualTest_band_bounds {j s : ℕ} (w : Pattern j s) (G : Set ℝ) (v : ℝ × ℝ) :
    residualTest w (bandTest G) v ∈ Icc (0:ℝ) 1 := by
  unfold residualTest
  rcases bandTest_zero_or_one G _ with h | h <;> rw [h] <;> constructor <;> norm_num

private theorem square_volume : volume.real (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) = 1 := by
  rw [Measure.volume_eq_prod,measureReal_prod_prod]
  norm_num [Real.volume_real_Icc]

/-- Uniform in the earlier split j and in the angular set. This supplies
the finite initial levels in a uniform-in-depth smoothing argument. -/
theorem normalizedChart_initial_bound (G : Set ℝ) (j s : ℕ) :
    normalizedChart G j s ≤ (4:ℝ)^s/64 := by
  let X := Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1
  let c := (Fintype.card (Pattern j s) : ℝ)
  have hc : 0 < c := by dsimp [c]; rw [pattern_count]; positivity [kernelScale_pos (j+1)]
  have hsum : (∑ w : Pattern j s,
      (S (kernelScale (j+1)) (digitAxis w.1) (digitAxis w.2))⁻¹ *
      ∫ v in X, residualTest w (bandTest G) v) ≤ c/4 := by
    calc
      _ ≤ ∑ _w : Pattern j s, (1/4:ℝ) := by
        apply Finset.sum_le_sum
        intro w _
        have hs := (parameter_bounds (scale_bounds j).1 (scale_bounds j).2
          (digitAxis_admissible w.1) (digitAxis_admissible w.2)).1.1
        have hin : (∫ v in X, residualTest w (bandTest G) v) ≤ 1 := by
          calc
            _ ≤ ∫ _v in X, (1:ℝ) := integral_mono_of_nonneg
              (Eventually.of_forall fun v => (residualTest_band_bounds w G v).1)
              (integrableOn_const ((isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne))
              (Eventually.of_forall fun v => (residualTest_band_bounds w G v).2)
            _ = _ := by rw [setIntegral_const,smul_eq_mul,square_volume]; ring
        calc
          _ ≤ (S (kernelScale (j+1)) (digitAxis w.1) (digitAxis w.2))⁻¹ * 1 :=
            mul_le_mul_of_nonneg_left hin (inv_nonneg.mpr (by linarith))
          _ ≤ 1/4 := by
            rw [mul_one,← one_div]
            exact one_div_le_one_div_of_le (by norm_num) hs
      _ = c/4 := by simp [c]; ring
  unfold normalizedChart
  have havg := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hc.le)
  calc
    _ ≤ 1/(16*kernelScale s)*(c⁻¹*(c/4)) :=
      mul_le_mul_of_nonneg_left havg (by positivity [kernelScale_pos s])
    _ = _ := by
      rw [show c⁻¹*(c/4) = 1/4 by field_simp]
      simp only [kernelScale,div_pow,one_pow]
      field_simp
      ring

end Favard.TriplePatterns
