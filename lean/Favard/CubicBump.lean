import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! A compactly supported smooth cutoff and its Fourier estimates. -/

noncomputable section
open MeasureTheory
open scoped FourierTransform NNReal ContDiff

namespace Favard

private def cubicBumpData : ContDiffBump (0 : ℝ) :=
  ⟨100, 101, by norm_num, by norm_num⟩

/-- A smooth cutoff with a plateau on `[-100, 100]`. -/
def cubicBump (x : ℝ) : ℝ := cubicBumpData x

theorem cubicBump_nonneg (x : ℝ) : 0 ≤ cubicBump x := cubicBumpData.nonneg

theorem cubicBump_le_one (x : ℝ) : cubicBump x ≤ 1 := cubicBumpData.le_one

theorem cubicBump_eq_one {x : ℝ} (hx : |x| ≤ 100) : cubicBump x = 1 :=
  cubicBumpData.one_of_mem_closedBall
    (by simpa [Metric.mem_closedBall, Real.dist_eq, cubicBumpData] using hx)

theorem cubicBump_eq_zero {x : ℝ} (hx : 101 ≤ |x|) : cubicBump x = 0 :=
  cubicBumpData.zero_of_le_dist (by simpa [Real.dist_eq, cubicBumpData] using hx)

theorem cubicBump_contDiff : ContDiff ℝ ∞ cubicBump := cubicBumpData.contDiff

theorem cubicBump_continuous : Continuous cubicBump := cubicBump_contDiff.continuous

theorem cubicBump_hasCompactSupport : HasCompactSupport cubicBump := cubicBumpData.hasCompactSupport

theorem cubicBump_lipschitz : ∃ K : ℝ≥0, LipschitzWith K cubicBump :=
  ContDiff.lipschitzWith_of_hasCompactSupport cubicBump_hasCompactSupport cubicBump_contDiff (by simp)

theorem cubicBump_integrable : Integrable cubicBump :=
  cubicBump_continuous.integrable_of_hasCompactSupport cubicBump_hasCompactSupport

private theorem cubicBump_complex_support : HasCompactSupport (fun x => (cubicBump x : ℂ)) :=
  cubicBump_hasCompactSupport.comp_left Complex.ofReal_zero

private theorem cubicBump_complex_contDiff : ContDiff ℝ ∞ (fun x => (cubicBump x : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp cubicBump_contDiff

theorem cubicBump_integrable_complex : Integrable (fun x => (cubicBump x : ℂ)) :=
  cubicBump_complex_contDiff.continuous.integrable_of_hasCompactSupport cubicBump_complex_support

/-- Fourier transform with Mathlib's normalization. -/
def cubicBumpFourier : ℝ → ℂ := 𝓕 (fun x => (cubicBump x : ℂ))

theorem norm_cubicBumpFourier_le (s : ℝ) : ‖cubicBumpFourier s‖ ≤ ∫ x, cubicBump x := by
  simpa only [cubicBumpFourier, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (cubicBump_nonneg _)]
    using Real.norm_fourier_le_integral_norm (fun x => (cubicBump x : ℂ)) s

private theorem cubicBump_first_moment : Integrable (fun x : ℝ => x • (cubicBump x : ℂ)) :=
  (continuous_id.smul cubicBump_complex_contDiff.continuous).integrable_of_hasCompactSupport
    (cubicBump_complex_support.smul_left (f := id))

private theorem cubicBumpFourier_derivative (s : ℝ) :
    HasDerivAt cubicBumpFourier (𝓕 (fun x : ℝ => (-2 * Real.pi * Complex.I * x) • (cubicBump x : ℂ)) s) s :=
  Real.hasDerivAt_fourier cubicBump_integrable_complex cubicBump_first_moment s

theorem cubicBumpFourier_continuous : Continuous cubicBumpFourier :=
  continuous_iff_continuousAt.mpr fun s => (cubicBumpFourier_derivative s).continuousAt

theorem cubicBumpFourier_lipschitz : ∃ K : ℝ≥0, LipschitzWith K cubicBumpFourier := by
  let f : ℝ → ℂ := fun x => (-2 * Real.pi * Complex.I * x) • (cubicBump x : ℂ)
  let K : ℝ := ∫ x, ‖f x‖
  have hK : 0 ≤ K := integral_nonneg fun _ => norm_nonneg _
  refine ⟨⟨K, hK⟩, lipschitzWith_of_nnNorm_deriv_le
    (fun s => (cubicBumpFourier_derivative s).differentiableAt) (fun s => ?_)⟩
  apply NNReal.coe_le_coe.mp
  change ‖deriv cubicBumpFourier s‖ ≤ K
  rw [(cubicBumpFourier_derivative s).deriv]
  exact Real.norm_fourier_le_integral_norm f s

private theorem cubicBump_iteratedDeriv_integrable (n : ℕ) :
    Integrable (iteratedDeriv n (fun x => (cubicBump x : ℂ))) := by
  apply (cubicBump_complex_contDiff.continuous_iteratedDeriv n (by simp)).integrable_of_hasCompactSupport
  induction n with
  | zero => simpa using cubicBump_complex_support
  | succ n ih => rw [iteratedDeriv_succ]; exact ih.deriv

theorem cubicBumpFourier_integrable : Integrable cubicBumpFourier := by
  let C := (∫ x, ‖(cubicBump x : ℂ)‖) + (4 * Real.pi ^ 2)⁻¹ *
    ∫ x, ‖iteratedDeriv 2 (fun y => (cubicBump y : ℂ)) x‖
  refine (integrable_inv_one_add_sq.const_mul C).mono'
    cubicBumpFourier_continuous.aestronglyMeasurable (ae_of_all _ fun s => ?_)
  change ‖𝓕 (fun x => (cubicBump x : ℂ)) s‖ ≤ C * (1 + s ^ 2)⁻¹
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  rw [mul_comm]
  exact Real.one_add_sq_mul_norm_fourier_le (cubicBump_complex_contDiff.of_le (by simp))
    (fun n _ => cubicBump_iteratedDeriv_integrable n) s

end Favard
