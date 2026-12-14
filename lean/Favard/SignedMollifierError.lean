import Favard.SignedMollifierFourier
import Favard.SignedSpectrumIntegral

/-! Uniform evaluation of the six smoothing errors against a finite probability law. -/
noncomputable section
open MeasureTheory Set Finset
open scoped FourierTransform
namespace Favard

def signedFiniteCharacteristic {ι : Type*} [Fintype ι] (w Y : ι → ℝ) (s : ℝ) : ℂ :=
  ∑ i, (w i:ℂ)*fourierAtom (Y i) s

theorem signedFiniteCharacteristic_continuous {ι : Type*} [Fintype ι] (w Y : ι → ℝ) :
    Continuous (signedFiniteCharacteristic w Y) := by unfold signedFiniteCharacteristic fourierAtom; fun_prop

theorem signedFiniteCharacteristic_bound {ι : Type*} [Fintype ι] {w : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hp : ∑ i, w i = 1) (Y : ι → ℝ) (s : ℝ) :
    ‖signedFiniteCharacteristic w Y s‖ ≤ 1 := by
  apply (norm_sum_le _ _).trans
  simp only [norm_mul,norm_fourierAtom,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hw _),hp,le_rfl]

private theorem high_of_envelope {N : ℕ} {T u s C M : ℝ} (hT : 0 < T) (hu : 0 < u) (hs : 0 < |s|)
    (hM : 0 ≤ M) (h : (1+(u*|s/T|)^N)*M ≤ C) : M ≤ C*(T/(u*|s|))^N := by
  have hd : 0 < u*|s/T| := by rw [abs_div,abs_of_pos hT]; positivity
  have hi := (le_div_iff₀ (pow_pos hd N)).mpr
    (show M*(u*|s/T|)^N ≤ C by
      rw [add_mul,one_mul] at h
      rw [mul_comm]
      exact (le_add_of_nonneg_left hM).trans h)
  refine hi.trans_eq ?_
  rw [div_eq_mul_inv C,← inv_pow,abs_div,abs_of_pos hT,← mul_div_assoc,inv_div]

/-- Uniform endpoint expectation and high-frequency input for the smoothed main term. -/
theorem signedMollifier_cutoff_bounds :
    ∃ C ≥ 0, ∀ {T : ℝ}, 1 ≤ T →
      (∀ (e : Bool) {p : ℝ}, p ∈ Icc (0:ℝ) (1/4) → ∀ s : ℝ, signedFrequencyRadius T < |s| →
        ‖𝓕 (fun x => (signedMollifiedPulse e p (signedMollifierRadius T) x : ℂ)) (s/T)‖ ≤
          C*(T/(signedMollifierRadius T*|s|))^160) ∧
      (∀ {ι : Type} [Fintype ι] (w Y : ι → ℝ), (∀ i, 0 ≤ w i) → (∑ i, w i) = 1 →
        ∀ c v : ℝ, T*(∑ i, w i*signedEndpointBump (signedMollifierRadius T) c (v-T*Y i)) ≤
          C*signedMollifierRadius T*signedLowMass T (signedFiniteCharacteristic w Y) + 2*C*T⁻¹/159) := by
  obtain ⟨C,hC,h⟩ := signedMollifier_fourier_envelope 160
  refine ⟨C,hC,fun {T} hT => ?_⟩
  have hT' : 0 < T := by linarith
  let u := signedMollifierRadius T
  have hu : 0 < u := by dsimp [u,signedMollifierRadius]; positivity
  have hu' : u ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hT (by norm_num)
  have hR : 0 < signedFrequencyRadius T := by unfold signedFrequencyRadius; positivity
  constructor
  · intro e p hp s hs
    exact high_of_envelope hT' hu (hR.trans hs) (norm_nonneg _) ((h hu (s/T)).2 e p hp)
  · intro ι _ w Y hw hw' c v
    let F (x : ℝ) := (signedEndpointBump u c x : ℂ)
    let L (s : ℝ) := signedFiniteCharacteristic w Y s
    obtain ⟨hc,hi,hfi⟩ := signedEndpointBump_fourier_admissible hu c
    have hEq := signedFiniteLaw_fourier_inversion w Y hc hi hfi hT' v
    have hh := signed_frozen_fourier_error (C:=C) (A:=C) (G:=𝓕 F) (χ:=L)
      hT hC hC (phase:=fourierAtom (-v/T)) (fun s => (norm_fourierAtom _ _).le)
      (signedFiniteCharacteristic_continuous w Y) (signedFiniteCharacteristic_bound hw hw' Y)
      (fun s => by
        have he := (h hu s).1 c
        have hn := norm_nonneg (𝓕 F s)
        have hpow : 0 ≤ (u*|s|)^160 := by positivity
        change (1+(u*|s|)^160)*‖𝓕 F s‖ ≤ C*u at he
        rw [add_mul,one_mul] at he
        exact (le_add_of_nonneg_right (mul_nonneg hpow hn)).trans he)
      (fun s hs => high_of_envelope hT' hu (hR.trans hs) (norm_nonneg _)
        (((h hu (s/T)).1 c).trans (mul_le_of_le_one_right hC hu')))
    change ‖∫ s, fourierAtom (-v/T) s * 𝓕 F (s/T) * signedFiniteCharacteristic w Y s‖ ≤ _ at hh
    rw [show (∫ s, fourierAtom (-v/T) s * 𝓕 F (s/T) * signedFiniteCharacteristic w Y s) =
      (T:ℂ)*(∑ i, (w i:ℂ)*F (v-T*Y i)) from hEq.symm] at hh
    have hre : (T:ℂ)*(∑ i, (w i:ℂ)*F (v-T*Y i)) =
        ((T*∑ i, w i*signedEndpointBump u c (v-T*Y i) : ℝ):ℂ) := by simp [F]
    rw [hre,Complex.norm_real,Real.norm_eq_abs] at hh
    exact (le_abs_self _).trans hh

/-- After averaging over a finite law, all six endpoint terms are paid uniformly
at each translate `v`. This permits integration against the outer tests. -/
theorem signedMollifier_law_discrepancy {ι : Type} [Fintype ι] {T u D : ℝ}
    (hT : 0 ≤ T) (hu : 0 < u) (w Y : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (h : ∀ c v : ℝ, T*(∑ i, w i*signedEndpointBump u c (v-T*Y i)) ≤ D)
    (e : Bool) (p v : ℝ) :
    |T*(∑ i, w i*signedResidualPulse e p (v-T*Y i)) -
      T*(∑ i, w i*signedMollifiedPulse e p u (v-T*Y i))| ≤ 6*D := by
  rw [abs_sub_comm,← mul_sub,abs_mul,abs_of_nonneg hT,← sum_sub_distrib]
  have hsum : |∑ i, (w i*signedMollifiedPulse e p u (v-T*Y i) - w i*signedResidualPulse e p (v-T*Y i))| ≤
      ∑ i, w i*signedEndpointSum u p (v-T*Y i) := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    rw [← mul_sub,abs_mul,abs_of_nonneg (hw i)]
    exact mul_le_mul_of_nonneg_left (signedMollifier_sandwich e p hu _) (hw i)
  apply (mul_le_mul_of_nonneg_left hsum hT).trans
  simp only [signedEndpointSum,mul_add,sum_add_distrib]
  linarith only [h (1/2-p/2) v,h (1/2+p/2) v,h (1/4) v,h (1/4+p/2) v,h (3/4-p/2) v,h (3/4) v]

end Favard
