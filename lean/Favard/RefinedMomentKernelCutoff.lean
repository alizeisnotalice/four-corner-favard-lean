import Favard.RefinedMomentKernelFourier
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! An actual real Schwartz reproducing kernel with a prescribed Fourier plateau. -/
noncomputable section
open MeasureTheory Set Complex FourierTransform SchwartzMap
open scoped ComplexConjugate SchwartzMap ContDiff
namespace Favard

/-- The inverse transform of a real even frequency function takes real values. -/
theorem refinedKernel_fourierInv_real {f : ℝ → ℝ} (he : Function.Even f) (x : ℝ) :
    (↑((𝓕⁻ (fun ξ => (f ξ : ℂ)) x).re) : ℂ) = 𝓕⁻ (fun ξ => (f ξ : ℂ)) x := by
  let F := fun ξ => refinedKernelPhase (ξ*x) * (f ξ : ℂ)
  have h (ξ : ℝ) : conj (F ξ) = F (-ξ) := by
    dsimp [F]
    rw [map_mul,Complex.conj_ofReal,he ξ,neg_mul,refinedKernelPhase_neg]
  have hn : (∫ ξ : ℝ, F (-ξ)) = ∫ ξ : ℝ, F ξ := by
    have hs := Measure.integral_comp_mul_left F (-1)
    simpa using hs
  have hw : conj (∫ ξ, F ξ) = ∫ ξ, F ξ := by
    rw [← integral_conj]
    simpa only [h] using hn
  rw [refinedKernel_fourierInv_eq]
  change (↑((∫ ξ, F ξ).re):ℂ) = ∫ ξ, F ξ
  apply Complex.ext
  · simp
  · have hi := congrArg Complex.im hw
    simp only [Complex.conj_im] at hi
    simp only [Complex.ofReal_im]
    linarith only [hi]

/-- The real frequency cutoff. It is one on the closed radius-`R` window. -/
def refinedCutoffProfile (R x : ℝ) : ℝ :=
  Real.smoothTransition (((R+1)^2-x^2)/(2*R+1))

theorem refinedCutoffProfile_even (R : ℝ) : Function.Even (refinedCutoffProfile R) := by
  intro x
  simp [refinedCutoffProfile]

theorem refinedCutoffProfile_plateau {R x : ℝ} (hR : 0 ≤ R) (hx : |x| ≤ R) :
    refinedCutoffProfile R x = 1 := by
  apply Real.smoothTransition.one_of_one_le
  have h := pow_le_pow_left₀ (abs_nonneg x) hx 2
  rw [sq_abs] at h
  exact (le_div_iff₀ (by linarith : 0 < 2*R+1)).mpr (by nlinarith only [h])

theorem refinedCutoffProfile_off {R x : ℝ} (hR : 0 ≤ R) (hx : R+1 ≤ |x|) :
    refinedCutoffProfile R x = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  have h := pow_le_pow_left₀ (show 0 ≤ R+1 by linarith) hx 2
  rw [sq_abs] at h
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (by linarith)

private theorem refinedCutoff_compact {R : ℝ} (hR : 0 ≤ R) :
    HasCompactSupport (fun x => (refinedCutoffProfile R x : ℂ)) := by
  apply HasCompactSupport.intro (isCompact_Icc (a := -(R+1)) (b := R+1))
  intro x hx
  rw [refinedCutoffProfile_off hR (le_of_not_ge fun h => hx (abs_le.mp h)),Complex.ofReal_zero]

private theorem refinedCutoff_smooth (R : ℝ) :
    ContDiff ℝ ∞ (fun x => (refinedCutoffProfile R x : ℂ)) := by
  unfold refinedCutoffProfile
  apply Complex.ofRealCLM.contDiff.comp
  exact Real.smoothTransition.contDiff.comp (by fun_prop)

/-- Compactly supported Schwartz representative of the plateau. -/
def refinedReproducerSpectrum (R : ℝ) (hR : 0 ≤ R) : 𝓢(ℝ, ℂ) :=
  (refinedCutoff_compact hR).toSchwartzMap (refinedCutoff_smooth R)

/-- Real Schwartz kernel that reproduces every frequency of magnitude at most `R`. -/
def refinedReproducer (R : ℝ) (hR : 0 ≤ R) : 𝓢(ℝ, ℝ) :=
  (𝓕⁻ (refinedReproducerSpectrum R hR)).postcompCLM Complex.reCLM

theorem refinedReproducer_ofReal (R : ℝ) (hR : 0 ≤ R) (x : ℝ) :
    (refinedReproducer R hR x : ℂ) = (𝓕⁻ (refinedReproducerSpectrum R hR)) x := by
  unfold refinedReproducer
  rw [postcompCLM_apply]
  have hk : (refinedReproducerSpectrum R hR : ℝ → ℂ) =
    fun y => (refinedCutoffProfile R y : ℂ) := rfl
  have hh := congr_fun (SchwartzMap.fourierInv_coe (refinedReproducerSpectrum R hR)) x
  rw [hk] at hh
  rw [Complex.reCLM_apply,hh]
  exact refinedKernel_fourierInv_real (refinedCutoffProfile_even R) x

theorem refinedReproducer_fourier (R : ℝ) (hR : 0 ≤ R) (ξ : ℝ) :
    𝓕 (fun x => (refinedReproducer R hR x : ℂ)) ξ = refinedCutoffProfile R ξ := by
  simp_rw [refinedReproducer_ofReal]
  rw [← SchwartzMap.fourier_coe, fourier_fourierInv_eq]
  rfl

/-- The Fourier plateau of the actual real Schwartz kernel. -/
theorem refinedReproducer_one (R : ℝ) (hR : 0 ≤ R) {ξ : ℝ} (hξ : |ξ| ≤ R) :
    𝓕 (fun x => (refinedReproducer R hR x : ℂ)) ξ = 1 := by
  rw [refinedReproducer_fourier,refinedCutoffProfile_plateau hR hξ,Complex.ofReal_one]

end Favard
