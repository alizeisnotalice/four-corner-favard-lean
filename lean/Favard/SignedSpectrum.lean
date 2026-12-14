import Favard.SignedChangePulse
import Favard.CubicSpectrum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! The mean-zero signed residual has first-order Fourier cancellation,
independently of its position in a frozen triple. -/
noncomputable section
open MeasureTheory Set Filter
open scoped FourierTransform
namespace Favard

/-- The Boolean selects the positive majorant when true, and the signed pulse when false. -/
def signedResidualPulse (majorant : Bool) (p x : ℝ) : ℝ :=
  if majorant then birthPulse p x + deathPulse p x else birthPulse p x - deathPulse p x

theorem signedResidualPulse_base {t : ℝ} (ht : 1/2 ≤ t) :
    signedChange 0 t =ᵐ[volume] signedResidualPulse false (tilt t) := signedChange_zero_pulses ht

private theorem band_nonneg (a b x : ℝ) : 0 ≤ changeBand a b x :=
  indicator_nonneg (fun _ _ => zero_le_one) x

private theorem birth_nonneg (p x : ℝ) : 0 ≤ birthPulse p x := band_nonneg _ _ _
private theorem death_nonneg (p x : ℝ) : 0 ≤ deathPulse p x :=
  add_nonneg (band_nonneg _ _ _) (band_nonneg _ _ _)

theorem signedResidualPulse_integrable (e : Bool) (p : ℝ) : Integrable (signedResidualPulse e p) := by
  have hb : Integrable (birthPulse p) := integrable_changeBand _ _
  have hd : Integrable (deathPulse p) := (integrable_changeBand _ _).add (integrable_changeBand _ _)
  cases e
  · exact hb.sub hd
  · exact hb.add hd

theorem signedResidualPulse_integral_zero {p : ℝ} (hp : 0 ≤ p) :
    (∫ x, signedResidualPulse false p x) = 0 := by
  change (∫ x, birthPulse p x - deathPulse p x) = 0
  have hb : Integrable (birthPulse p) := integrable_changeBand _ _
  have hd : Integrable (deathPulse p) := (integrable_changeBand _ _).add (integrable_changeBand _ _)
  rw [integral_sub hb hd,
    integral_birthPulse hp,integral_deathPulse hp,sub_self]

theorem signedResidualPulse_abs_le (e : Bool) (p x : ℝ) :
    |signedResidualPulse e p x| ≤ birthPulse p x+deathPulse p x := by
  have hb := birth_nonneg p x
  have hd := death_nonneg p x
  cases e <;> apply abs_le.mpr <;>
    simp only [signedResidualPulse, Bool.false_eq_true, ↓reduceIte] <;> constructor <;> linarith

theorem signedResidualPulse_mass (e : Bool) {p : ℝ} (hp : 0 ≤ p) :
    (∫ x, |signedResidualPulse e p x|) ≤ 2*p := by
  have hb : Integrable (birthPulse p) := integrable_changeBand _ _
  have hd : Integrable (deathPulse p) := (integrable_changeBand _ _).add (integrable_changeBand _ _)
  have h := integral_mono (signedResidualPulse_integrable e p).abs (hb.add hd) (signedResidualPulse_abs_le e p)
  simp only [Pi.add_apply] at h
  rw [integral_add hb hd,integral_birthPulse hp,integral_deathPulse hp] at h
  linarith only [h]

theorem signedResidualPulse_off (e : Bool) {p : ℝ} (hp : p ≤ 1/4) {x : ℝ}
    (hx : x ∉ Icc (0:ℝ) 1) : signedResidualPulse e p x = 0 := by
  have off {a b : ℝ} (hl : 0 ≤ a) (hr : b ≤ 1) : changeBand a b x = 0 :=
    indicator_of_notMem (fun h : x ∈ Ioc a b => hx ⟨hl.trans h.1.le,h.2.trans hr⟩) _
  simp only [signedResidualPulse,birthPulse,deathPulse,off (a := 1/2-p/2) (by linarith)
    (by linarith : 1/2+p/2 ≤ 1),off (by norm_num : (0:ℝ) ≤ 1/4) (by linarith : 1/4+p/2 ≤ 1),
    off (by linarith : 0 ≤ 3/4-p/2) (by norm_num : (3/4:ℝ) ≤ 1),add_zero,sub_zero,ite_self]

theorem fourierAtom_sub_one_le (x s : ℝ) : ‖fourierAtom x s - 1‖ ≤ 2*Real.pi*|x| *|s| := by
  have he : fourierAtom x s = Complex.exp (Complex.I* ((-2*Real.pi*x*s : ℝ) : ℂ)) := by
    unfold fourierAtom phaseRate
    congr 1
    push_cast
    ring
  rw [he]
  refine (Real.norm_exp_I_mul_ofReal_sub_one_le (x := -2*Real.pi*x*s)).trans_eq ?_
  simp [abs_of_nonneg Real.pi_pos.le]

/-- Coupling two frozen residual variables on the same probability space. -/
theorem frozenCharacteristic_change {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    {d : ℝ} (h : ∀ᵐ ω ∂μ, |X ω-Y ω| ≤ d) (s : ℝ) :
    ‖(∫ ω, fourierAtom (X ω) s ∂μ) - (∫ ω, fourierAtom (Y ω) s ∂μ)‖ ≤ 2*Real.pi*d*|s| := by
  have hc : Continuous (fun x : ℝ => fourierAtom x s) := by unfold fourierAtom phaseRate; fun_prop
  have hi {f : Ω → ℝ} (hf : Measurable f) : Integrable (fun ω => fourierAtom (f ω) s) μ :=
    Integrable.of_bound (hc.measurable.comp hf).aestronglyMeasurable 1 (ae_of_all _ fun ω => (norm_fourierAtom _ _).le)
  rw [← integral_sub (hi hX) (hi hY)]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (integral_mono_ae ((hi hX).sub (hi hY)).norm (integrable_const (2*Real.pi*d*|s|)) ?_).trans_eq (by simp)
  filter_upwards [h] with ω hω
  have he := fourierAtom_add (X ω-Y ω) (Y ω) s
  rw [sub_add_cancel] at he
  change ‖fourierAtom (X ω) s-fourierAtom (Y ω) s‖ ≤ _
  rw [he,show fourierAtom (X ω-Y ω) s*fourierAtom (Y ω) s-fourierAtom (Y ω) s =
      (fourierAtom (X ω-Y ω) s-1)*fourierAtom (Y ω) s by ring,norm_mul,norm_fourierAtom,mul_one]
  exact (fourierAtom_sub_one_le _ _).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hω (by positivity)) (abs_nonneg _))

def signedPulseTransform (e : Bool) (p s : ℝ) := 𝓕 (fun x => (signedResidualPulse e p x : ℂ)) s

theorem signedPulseTransform_formula (e : Bool) (p s : ℝ) :
    signedPulseTransform e p s = ∫ x, fourierAtom x s * (signedResidualPulse e p x : ℂ) := by
  rw [signedPulseTransform,Real.fourier_real_eq_integral_exp_smul]
  congr 1
  funext x
  rw [smul_eq_mul]
  congr 2
  unfold phaseRate
  push_cast
  ring

theorem signedPulseTransform_bound (e : Bool) {p : ℝ} (hp : 0 ≤ p) (s : ℝ) :
    ‖signedPulseTransform e p s‖ ≤ 2*p := by
  refine (Real.norm_fourier_le_integral_norm _ _).trans ?_
  simpa only [Complex.norm_real,Real.norm_eq_abs] using signedResidualPulse_mass e hp

theorem signedPulseTransform_cancel {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1/4) (s : ℝ) :
    ‖signedPulseTransform false p s‖ ≤ 2*Real.pi*|s| := by
  let F := fun x => (signedResidualPulse false p x : ℂ)
  let K := 2*Real.pi*|s|
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hi : Integrable F := (signedResidualPulse_integrable false p).ofReal
  have hci : Integrable (fun x => fourierAtom x s * F x) := by
    have hc : Continuous (fun x : ℝ => fourierAtom x s) := by unfold fourierAtom phaseRate; fun_prop
    apply hi.mono ((hc.aestronglyMeasurable).mul hi.aestronglyMeasurable)
    exact ae_of_all _ fun x => by simp [norm_fourierAtom]
  have hz : (∫ x, F x) = 0 := by simp only [F,integral_complex_ofReal,signedResidualPulse_integral_zero hp,Complex.ofReal_zero]
  rw [signedPulseTransform_formula]
  change ‖∫ x, fourierAtom x s * F x‖ ≤ K
  rw [← sub_zero (∫ x, fourierAtom x s * F x),← hz,← integral_sub hci hi]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hh := integral_mono ((hci.sub hi).norm) (hi.norm.const_mul K) (fun x => by
    change ‖fourierAtom x s * F x-F x‖ ≤ K*‖F x‖
    rw [← sub_one_mul,norm_mul]
    by_cases hx : x ∈ Icc (0:ℝ) 1
    · apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      have hx' : |x| ≤ 1 := by simpa only [abs_of_nonneg hx.1] using hx.2
      exact (fourierAtom_sub_one_le x s).trans (mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right (by positivity : 0 ≤ 2*Real.pi) hx') (abs_nonneg s))
    · simp [F,signedResidualPulse_off false hu hx])
  rw [integral_const_mul] at hh
  refine hh.trans (mul_le_of_le_one_right hK ?_)
  have hb := signedResidualPulse_mass false hp
  simp only [F,Complex.norm_real,Real.norm_eq_abs]
  linarith

theorem signedResidualPulse_majorant_eq_abs {p : ℝ} (hu : p ≤ 1/4) (x : ℝ) :
    signedResidualPulse true p x = |signedResidualPulse false p x| := by
  by_cases h : x ∈ Ioc (1/2-p/2) (1/2+p/2)
  · have ha : x ∉ Ioc (1/4) (1/4+p/2) := fun hx => by linarith [hx.2,h.1]
    have hb : x ∉ Ioc (3/4-p/2) (3/4) := fun hx => by linarith [hx.1,h.2]
    have hd : deathPulse p x = 0 := by
      unfold deathPulse changeBand
      rw [indicator_of_notMem ha,indicator_of_notMem hb,add_zero]
    simp [signedResidualPulse,hd,abs_of_nonneg (birth_nonneg p x)]
  · have hz : birthPulse p x = 0 := by unfold birthPulse changeBand; rw [indicator_of_notMem h]
    simp [signedResidualPulse,hz,abs_of_nonneg (death_nonneg p x)]

private theorem signedPulseTransform_le_one (e : Bool) {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1/4) (s : ℝ) :
    ‖signedPulseTransform e p s‖ ≤ 1 := (signedPulseTransform_bound e hp s).trans (by linarith)

/-- The two outer factors suffice for cancellation for every permutation of j,f,f. -/
theorem signedOuterTransforms_cancel (e₁ e₃ : Bool) (he : e₁ = false ∨ e₃ = false)
    {p a c : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1/4) (ha : |a| ≤ 1) (hc : |c| ≤ 1) (s : ℝ) :
    ‖signedPulseTransform e₁ p (a*s)*signedPulseTransform e₃ p (c*s)‖ ≤
      (2*Real.pi)*min 1 |s| := by
  have h₁ := signedPulseTransform_le_one e₁ hp hu (a*s)
  have h₃ := signedPulseTransform_le_one e₃ hp hu (c*s)
  rw [norm_mul]
  have hbase : ‖signedPulseTransform e₁ p (a*s)‖*‖signedPulseTransform e₃ p (c*s)‖ ≤ 1 :=
    (mul_le_of_le_one_right (norm_nonneg _) h₃).trans h₁
  have hcut (r : ℝ) (hr : |r| ≤ 1) : ‖signedPulseTransform false p (r*s)‖ ≤ 2*Real.pi*|s| := by
    refine (signedPulseTransform_cancel hp hu _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg s) hr) (by positivity)
  have hl : ‖signedPulseTransform e₁ p (a*s)‖*‖signedPulseTransform e₃ p (c*s)‖ ≤ 2*Real.pi*|s| := by
    rcases he with h|h
    · subst e₁
      exact (mul_le_of_le_one_right (norm_nonneg _) h₃).trans (hcut a ha)
    · subst e₃
      exact (mul_le_of_le_one_left (norm_nonneg _) h₁).trans (hcut c hc)
  rcases le_total (1:ℝ) |s| with hs|hs
  · rw [min_eq_left hs,mul_one]
    exact hbase.trans (by linarith [Real.two_le_pi])
  · simpa only [min_eq_right hs] using hl

theorem signed_cutoff_interpolation {T : ℝ} (hT : 0 < T) (s : ℝ) :
    min 1 |s/T| ≤ T^(-1/16:ℝ)*cubicWeight s := by
  have h : min 1 |s/T| ≤ |s/T|^(1/16:ℝ) := by
    rcases le_total (1:ℝ) |s/T| with hs|hs
    · rw [min_eq_left hs]; exact Real.one_le_rpow hs (by norm_num)
    · rw [min_eq_right hs]; exact Real.self_le_rpow_of_le_one (abs_nonneg _) hs (by norm_num)
  refine h.trans ?_
  rw [abs_div,abs_of_pos hT,Real.div_rpow (abs_nonneg _) hT.le,show (-1/16:ℝ) = -(1/16) by ring,
      Real.rpow_neg hT.le,cubicWeight,div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) (by linarith) (by norm_num)) (by positivity)

end Favard
#print axioms Favard.signedPulseTransform_cancel
#print axioms Favard.frozenCharacteristic_change
