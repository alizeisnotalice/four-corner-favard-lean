import Favard.SignedMollifierError
import Favard.SignedSpectrumFubini

/-! The signed frozen integral in (8), for every finite probability law, including
atomic laws, and every permutation of the two signed residuals and one majorant. -/
noncomputable section
open MeasureTheory Set Finset
open scoped FourierTransform
namespace Favard

private theorem measurable_pulse (e : Bool) (p : ℝ) : Measurable (signedResidualPulse e p) := by
  have h (a b : ℝ) : Measurable (changeBand a b) := measurable_const.indicator measurableSet_Ioc
  cases e
  · exact (h _ _).sub ((h _ _).add (h _ _))
  · exact (h _ _).add ((h _ _).add (h _ _))

private theorem pulseBound (e : Bool) (p x : ℝ) : |signedResidualPulse e p x| ≤ 3 := by
  have h (a b : ℝ) : changeBand a b x ≤ 1 := by by_cases hx : x ∈ Ioc a b <;> simp [changeBand,hx]
  apply (signedResidualPulse_abs_le e p x).trans
  dsimp only [birthPulse,deathPulse]
  linarith only [h (1/2-p/2) (1/2+p/2),h (1/4) (1/4+p/2),h (3/4-p/2) (3/4)]

private def unitDouble (f : ℝ × ℝ → ℝ) := ∫ x in Icc (0:ℝ) 1, ∫ y in Icc (0:ℝ) 1, f (x,y)

private theorem unitDouble_error {f g : ℝ × ℝ → ℝ} (hf : Measurable f) (hg : Measurable g)
    {K D : ℝ} (hb : ∀ p, |f p| ≤ K) (he : ∀ p, |f p-g p| ≤ D) :
    |unitDouble f-unitDouble g| ≤ D := by
  let μ := volume.restrict (Icc (0:ℝ) 1)
  haveI : IsProbabilityMeasure μ := ⟨by simp [μ,Real.volume_Icc]⟩
  have hi : Integrable f (μ.prod μ) := Integrable.of_bound hf.aestronglyMeasurable K
    (ae_of_all _ fun x => hb x)
  have hdiff : Integrable (fun p => f p-g p) (μ.prod μ) := Integrable.of_bound
    (hf.sub hg).aestronglyMeasurable D (ae_of_all _ fun p => he p)
  have hi' : Integrable g (μ.prod μ) := by
    simpa only [sub_sub_cancel] using hi.sub' hdiff
  change |(∫ x, ∫ y, f (x,y) ∂μ ∂μ) - (∫ x, ∫ y, g (x,y) ∂μ ∂μ)| ≤ D
  rw [← integral_prod _ hi,← integral_prod _ hi',← integral_sub hi hi']
  simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using
    norm_integral_le_of_norm_le_const (μ := μ.prod μ)
      (f := fun p => f p-g p) (ae_of_all _ fun p => he p)

/-- Uniform frozen signed-integral estimate with the classical Fourier transform
of the discrete conditional law. -/
theorem signedMollifier_frozen_integral :
    ∃ K > 0, ∀ {ι : Type} [Fintype ι] (w Y : ι → ℝ), (∀ i, 0 ≤ w i) → ∑ i, w i = 1 →
    ∀ (e₁ e₂ e₃ : Bool), (e₁ = false ∨ e₃ = false) → ∀ {p T a c : ℝ}, 0 ≤ p → p ≤ 1/4 →
      1 ≤ T → |a| ≤ 1 → |c| ≤ 1 → ∀ v₀ : ℝ,
      |∫ x in Icc (0:ℝ) 1, ∫ y in Icc (0:ℝ) 1,
        signedResidualPulse e₁ p x * signedResidualPulse e₃ p y *
          (T*∑ i, w i*signedResidualPulse e₂ p (a*x+c*y+v₀-T*Y i))| ≤
        K*signedMollifierRadius T*(1+signedLowMass T (signedFiniteCharacteristic w Y)) := by
  obtain ⟨C,hC,hcut⟩ := signedMollifier_cutoff_bounds
  refine ⟨60*(C+1)+2*Real.pi,by positivity,?_⟩
  intro ι _ w Y hw hsum e₁ e₂ e₃ hs p T a c hp hp' hT ha hc v₀
  let χ := signedFiniteCharacteristic w Y
  let u := signedMollifierRadius T
  let B := signedLowMass T χ
  let D := C*u*B + 2*C*T⁻¹/159
  let H (v : ℝ) := T*(∑ i, w i*signedResidualPulse e₂ p (v-T*Y i))
  let S (v : ℝ) := T*(∑ i, w i*signedMollifiedPulse e₂ p u (v-T*Y i))
  let W (q : ℝ × ℝ) := signedResidualPulse e₁ p q.1 * signedResidualPulse e₃ p q.2
  let V (q : ℝ × ℝ) := a*q.1+c*q.2+v₀
  let f (q : ℝ × ℝ) := W q * H (V q)
  let g (q : ℝ × ℝ) := W q * S (V q)
  have ht : 0 < T := by linarith
  have hu : 0 < u := by dsimp [u,signedMollifierRadius]; positivity
  have hB : 0 ≤ B := signedLowMass_nonneg _ _
  have hD : 0 ≤ D := by dsimp [D]; positivity
  obtain ⟨hhi,hep⟩ := hcut hT
  have hE := signedMollifier_law_discrepancy ht.le hu w Y hw (hep w Y hw hsum) e₂ p
  have hW (q : ℝ × ℝ) : |W q| ≤ 9 := by
    dsimp [W]; rw [abs_mul]; nlinarith only [mul_le_mul (pulseBound e₁ p q.1)
      (pulseBound e₃ p q.2) (abs_nonneg _) (by norm_num)]
  have hH (v : ℝ) : |H v| ≤ 3*T := by
    dsimp [H]
    rw [abs_mul,abs_of_pos ht,mul_comm 3 T]
    apply mul_le_mul_of_nonneg_left _ ht.le
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ i, w i*3 := sum_le_sum fun i _ => by
        rw [abs_mul,abs_of_nonneg (hw i)]
        exact mul_le_mul_of_nonneg_left (pulseBound _ _ _) (hw i)
      _ = 3 := by rw [← sum_mul,hsum,one_mul]
  have hWM : Measurable W := ((measurable_pulse e₁ p).comp measurable_fst).mul
    ((measurable_pulse e₃ p).comp measurable_snd)
  have hVM : Continuous V := by dsimp [V]; fun_prop
  have hHM : Measurable H := by
    apply Measurable.const_mul
    exact Finset.measurable_sum _ fun i _ =>
      ((measurable_pulse e₂ p).comp (measurable_id.sub measurable_const)).const_mul _
  have hSM : Continuous S := by
    apply Continuous.const_mul
    exact continuous_finsetSum _ fun i _ =>
      ((signedMollifiedPulse_smooth e₂ p hu).continuous.comp (continuous_id.sub continuous_const)).const_mul _
  have hdoub : |unitDouble f-unitDouble g| ≤ 54*D := by
    apply unitDouble_error (hWM.mul (hHM.comp hVM.measurable)) (hWM.mul (hSM.comp hVM).measurable)
      (K := 9*(3*T))
    · intro q
      change |W q*H (V q)| ≤ _
      rw [abs_mul]
      exact mul_le_mul (hW q) (hH _) (abs_nonneg _) (by norm_num)
    · intro q
      change |W q*H (V q)-W q*S (V q)| ≤ _
      rw [← mul_sub,abs_mul]
      exact (mul_le_mul (hW q) (hE (V q)) (abs_nonneg _) (by norm_num)).trans_eq (by dsimp [D,u,B,χ]; ring)
  let F (x : ℝ) := (signedMollifiedPulse e₂ p u x : ℂ)
  obtain ⟨hF,hI,hFI⟩ := signedMollifiedPulse_fourier_admissible e₂ hp' hu
  have hinv := signedOuter_frozen_inversion w Y (F := F) hF hI hFI ht e₁ e₃ hp' a c v₀
  change _ = ∫ s, fourierAtom (-v₀/T) s*
    (signedPulseTransform e₁ p ((-a)*(s/T))*signedPulseTransform e₃ p ((-c)*(s/T)))*𝓕 F (s/T)*χ s at hinv
  have hle := signed_frozen_fourier_main e₁ e₃ hs hT hC hp hp'
    (a := -a) (c := -c) (by simpa using ha) (by simpa using hc)
    (phase := fourierAtom (-v₀/T)) (G := 𝓕 F) (χ := χ)
    (fun s => (norm_fourierAtom _ _).le)
    (fun s => (norm_fourier_signedMollifiedPulse e₂ hp hu s).trans (by linarith))
    (signedFiniteCharacteristic_continuous w Y) (signedFiniteCharacteristic_bound hw hsum Y)
    (hhi e₂ ⟨hp,hp'⟩)
  rw [← hinv] at hle
  have hgIntegral : ((unitDouble g:ℝ):ℂ) = ∫ x in Icc (0:ℝ) 1, ∫ y in Icc (0:ℝ) 1,
      (signedResidualPulse e₁ p x:ℂ)*(signedResidualPulse e₃ p y:ℂ)*
      ((T:ℂ)*∑ i, (w i:ℂ)*F (a*x+c*y+v₀-T*Y i)) := by
    simp [unitDouble,g,W,S,V,F,← integral_complex_ofReal]
  rw [← hgIntegral,Complex.norm_real,Real.norm_eq_abs] at hle
  have h₁ : T^(-1/16:ℝ) ≤ u := Real.rpow_le_rpow_of_exponent_le hT (by norm_num)
  have h₂ : T⁻¹ ≤ u := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hT (by norm_num)
  change |unitDouble f| ≤ _
  have htri : |unitDouble f| ≤ |unitDouble f-unitDouble g|+|unitDouble g| := by
    simpa using abs_add_le (unitDouble f-unitDouble g) (unitDouble g)
  change |unitDouble g| ≤ (2*Real.pi*T^(-1/16:ℝ))*B+2*C*T⁻¹/159 at hle
  change _ ≤ (60*(C+1)+2*Real.pi)*u*(1+B)
  dsimp only [D] at hdoub
  nlinarith only [hdoub,hle,htri,mul_le_mul_of_nonneg_right h₂ hC,
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ Real.pi_pos.le) hB,
    mul_nonneg hC hu.le, mul_nonneg (mul_nonneg hC hu.le) hB, hu.le,
    mul_nonneg hu.le hB,mul_nonneg Real.pi_pos.le hu.le]

end Favard
