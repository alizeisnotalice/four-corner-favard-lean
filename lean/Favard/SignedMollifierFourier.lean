import Favard.SignedMollifier
import Favard.SignedMollifierInversion
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport

/-! Uniform bounds for the Fourier transforms of the scaled main pulse and
its six endpoint bumps. Fixed compact smooth profiles give decay of every order. -/
noncomputable section
open MeasureTheory Set SchwartzMap FourierTransform
open scoped FourierTransform ContDiff Convolution SchwartzMap
namespace Favard

private theorem abs_fourier_affine (G : ℝ → ℂ) {u : ℝ} (hu : 0 < u) (c s : ℝ) :
    𝓕 (fun x => G ((x-c)/u)) s = (u:ℂ) * fourierAtom c s * 𝓕 G (u*s) := by
  rw [signedFourierIntegral,signedFourierIntegral]
  let K (x : ℝ) := fourierAtom x (u*s) * G x
  have hphase (x : ℝ) : fourierAtom c s * fourierAtom ((x-c)/u) (u*s) = fourierAtom x s := by
    unfold fourierAtom phaseRate
    rw [← Complex.exp_add]
    congr 1
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hu.ne']
    ring
  have he (x : ℝ) : fourierAtom x s * G ((x-c)/u) = fourierAtom c s * K ((x-c)/u) := by
    dsimp only [K]
    rw [← mul_assoc,hphase]
  simp_rw [he]
  rw [integral_const_mul, integral_sub_right_eq_self (fun x => K (x/u)) c, Measure.integral_comp_div,
    abs_of_pos hu, Complex.real_smul]
  dsimp only [K]
  ring

theorem fourier_signedEndpointBump {u : ℝ} (hu : 0 < u) (c s : ℝ) :
    ‖𝓕 (fun x => (signedEndpointBump u c x : ℂ)) s‖ =
      u * ‖𝓕 (fun x => (signedWideBump x : ℂ)) (u*s)‖ := by
  change ‖𝓕 (fun x => ((signedWideBump ((x-c)/u)):ℂ)) s‖ = _
  rw [abs_fourier_affine (fun x => (signedWideBump x : ℂ)) hu, norm_mul, norm_mul, norm_fourierAtom,
    mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hu]

theorem fourier_signedMollifier {u : ℝ} (hu : 0 < u) (s : ℝ) :
    𝓕 (fun x => (signedMollifier u x : ℂ)) s =
      𝓕 (fun x => (signedUnitBump.normed volume x : ℂ)) (u*s) := by
  let G (x : ℝ) := (signedUnitBump.normed volume x : ℂ)
  have he : (fun x => (signedMollifier u x : ℂ)) =
      ((u:ℂ)⁻¹) • (fun x : ℝ => G ((x-0)/u)) := by
    funext x
    simp [signedMollifier,G,smul_eq_mul]
  have hsm (f : ℝ → ℂ) (r : ℂ) : 𝓕 (r • f) s = r * 𝓕 f s := by
    rw [signedFourierIntegral,signedFourierIntegral,← integral_const_mul]
    congr 1
    funext x
    change fourierAtom x s * (r*f x) = r * (fourierAtom x s * f x)
    ring
  rw [he,hsm,abs_fourier_affine G hu,← mul_assoc,← mul_assoc,
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hu.ne'),one_mul]
  simp [fourierAtom,phaseRate,G]

theorem fourier_signedMollifiedPulse (e : Bool) (p : ℝ) {u : ℝ} (hu : 0 < u) (s : ℝ) :
    𝓕 (fun x => (signedMollifiedPulse e p u x : ℂ)) s =
      𝓕 (fun x => (signedUnitBump.normed volume x : ℂ)) (u*s) * signedPulseTransform e p s := by
  have he : (fun x => (signedMollifiedPulse e p u x : ℂ)) =
      (fun x => (signedMollifier u x : ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ]
        (fun x => (signedResidualPulse e p x : ℂ)) := by
    funext x
    simp only [signedMollifiedPulse,convolution_def,ContinuousLinearMap.lsmul_apply,smul_eq_mul,
      ← integral_complex_ofReal,ContinuousLinearMap.mul_apply',Complex.ofReal_mul]
  rw [he,← fourier_signedMollifier hu]
  exact Real.fourier_mul_convolution_eq (f₁ := fun x => (signedMollifier u x:ℂ))
    (f₂ := fun x => (signedResidualPulse e p x:ℂ))
    (integrable_of_integral_eq_one (signedMollifier_mass hu)).ofReal
    (signedResidualPulse_integrable e p).ofReal s

theorem norm_fourier_signedUnitBump (s : ℝ) : ‖𝓕 (fun x => (signedUnitBump.normed volume x : ℂ)) s‖ ≤ 1 := by
  refine (Real.norm_fourier_le_integral_norm _ _).trans_eq ?_
  simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (signedUnitBump.nonneg_normed _)]
  exact signedUnitBump.integral_normed

theorem norm_fourier_signedMollifiedPulse (e : Bool) {p u : ℝ} (hp : 0 ≤ p) (hu : 0 < u) (s : ℝ) :
    ‖𝓕 (fun x => (signedMollifiedPulse e p u x : ℂ)) s‖ ≤ 2*p := by
  rw [fourier_signedMollifiedPulse e p hu, norm_mul]
  exact (mul_le_mul (norm_fourier_signedUnitBump _) (signedPulseTransform_bound e hp s)
    (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

private theorem smoothFourier_majorant {G : ℝ → ℂ} (hc : ContDiff ℝ ∞ G)
    (hK : HasCompactSupport G) (N : ℕ) :
    ∃ C ≥ 0, ∀ s : ℝ, (1+|s|^N)*‖𝓕 G s‖ ≤ C := by
  let S := hK.toSchwartzMap hc
  let A : 𝓢(ℝ,ℂ) := 𝓕 S
  refine ⟨SchwartzMap.seminorm ℝ 0 0 A + SchwartzMap.seminorm ℝ N 0 A,by positivity,fun s => ?_⟩
  change (1+|s|^N)*‖A s‖ ≤ _
  simpa only [add_mul,one_mul,Real.norm_eq_abs] using
    add_le_add (A.norm_le_seminorm ℝ s) (A.norm_pow_mul_le_seminorm ℝ N s)

/-- One constant for all centers, scales, admissible widths, and choices of signed test.
The endpoint Fourier mass estimate carries an extra factor `u` at every frequency. -/
theorem signedMollifier_fourier_envelope (N : ℕ) :
    ∃ C ≥ 0, ∀ {u : ℝ}, 0 < u → ∀ s : ℝ,
      (∀ c : ℝ, (1+(u*|s|)^N)*‖𝓕 (fun x => (signedEndpointBump u c x : ℂ)) s‖ ≤ C*u) ∧
      (∀ e : Bool, ∀ p ∈ Icc (0:ℝ) (1/4), (1+(u*|s|)^N)*
        ‖𝓕 (fun x => (signedMollifiedPulse e p u x : ℂ)) s‖ ≤ C) := by
  have hs₁ : ContDiff ℝ ∞ (fun x => (signedWideBump x:ℂ)) :=
    Complex.ofRealCLM.contDiff.comp signedWideBump.contDiff
  have hs₂ : ContDiff ℝ ∞ (fun x => (signedUnitBump.normed volume x:ℂ)) :=
    Complex.ofRealCLM.contDiff.comp signedUnitBump.contDiff_normed
  obtain ⟨A,hA,ha⟩ := smoothFourier_majorant hs₁ (signedWideBump.hasCompactSupport.comp_left (g := Complex.ofReal) rfl) N
  obtain ⟨B,hB,hb⟩ := smoothFourier_majorant hs₂ (signedUnitBump.hasCompactSupport_normed.comp_left (g := Complex.ofReal) rfl) N
  refine ⟨A+B,by positivity,fun {u} hu s => ⟨fun c => ?_,fun e p hp => ?_⟩⟩
  · rw [fourier_signedEndpointBump hu]
    have h := ha (u*s)
    rw [abs_mul,abs_of_pos hu] at h
    nlinarith only [mul_le_mul_of_nonneg_right h hu.le, mul_nonneg hB hu.le]
  · rw [fourier_signedMollifiedPulse e p hu, norm_mul, ← mul_assoc]
    have h := hb (u*s)
    rw [abs_mul,abs_of_pos hu] at h
    have hp' : ‖signedPulseTransform e p s‖ ≤ 1 := (signedPulseTransform_bound e hp.1 s).trans (by linarith [hp.2])
    exact (mul_le_mul h hp' (norm_nonneg _) hB).trans (by linarith)

/-- Each of the two smooth tests meets all hypotheses of classical inversion. -/
theorem signedEndpointBump_fourier_admissible {u : ℝ} (hu : 0 < u) (c : ℝ) :
    let F := fun x => (signedEndpointBump u c x : ℂ)
    Continuous F ∧ Integrable F ∧ Integrable (𝓕 F) := by
  let F (x : ℝ) := (signedEndpointBump u c x : ℂ)
  have hc : ContDiff ℝ ∞ F := Complex.ofRealCLM.contDiff.comp
    (signedWideBump.contDiff.comp ((contDiff_id.sub (contDiff_const (c := c))).div_const u))
  have hK : HasCompactSupport F := HasCompactSupport.intro (isCompact_Icc (a:=c-2*u) (b:=c+2*u)) (by
    intro x hx
    have hh : 2*u ≤ |x-c| := le_of_not_gt fun h => hx
      ⟨by linarith [(abs_lt.mp h).1],by linarith [(abs_lt.mp h).2]⟩
    simp [F,signedEndpointBump_off hu hh])
  exact ⟨hc.continuous,hc.continuous.integrable_of_hasCompactSupport hK,
    (𝓕 (hK.toSchwartzMap hc)).integrable⟩

theorem signedMollifiedPulse_fourier_admissible (e : Bool) {p u : ℝ} (hp : p ≤ 1/4) (hu : 0 < u) :
    let F := fun x => (signedMollifiedPulse e p u x : ℂ)
    Continuous F ∧ Integrable F ∧ Integrable (𝓕 F) := by
  let F (x : ℝ) := (signedMollifiedPulse e p u x : ℂ)
  have hc : ContDiff ℝ ∞ F := Complex.ofRealCLM.contDiff.comp (signedMollifiedPulse_smooth e p hu)
  have hP := HasCompactSupport.intro isCompact_Icc (fun x hx => signedResidualPulse_off e hp hx)
  have hK : HasCompactSupport (signedMollifiedPulse e p u) :=
    (signedMollifier_compact hu).convolution _ hP
  have hK' : HasCompactSupport F := hK.comp_left (g := Complex.ofReal) rfl
  exact ⟨hc.continuous,hc.continuous.integrable_of_hasCompactSupport hK',
    (𝓕 (hK'.toSchwartzMap hc)).integrable⟩

end Favard
