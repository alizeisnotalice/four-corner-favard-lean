import Favard.RefinedMomentTests
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! The angular change of variables for the active-prefix part of the smoothed square test. -/
noncomputable section
open MeasureTheory Set Finset
namespace Favard

/-- The Jacobian bound for either sign of a transverse affine prefix map. -/
private theorem refined_affine_integral {g : ℝ → ℝ} (hg : Integrable g) (hg₀ : ∀ x, 0 ≤ g x)
    (a b c d S : ℝ) (hS : 0 < S) (hc : S ≤ |c|) :
    IntegrableOn (fun t => g (c*t+d)) (Ioc a b) ∧
      (∫ t in Ioc a b, g (c*t+d)) ≤ S⁻¹ * ∫ x, g x := by
  have hc₀ : c ≠ 0 := abs_pos.mp (hS.trans_le hc)
  have hd : Integrable (fun x => g (x+d)) := hg.comp_add_right d
  have hi := hd.comp_mul_left' hc₀
  refine ⟨hi.integrableOn,?_⟩
  calc
    _ ≤ ∫ t, g (c*t+d) :=
      setIntegral_le_integral hi (Filter.Eventually.of_forall fun _ => hg₀ _)
    _ = |c|⁻¹ * ∫ x, g x := by
      rw [Measure.integral_comp_mul_left (fun u => g (u+d)) c,
        smul_eq_mul, abs_inv, integral_add_right_eq_self]
    _ ≤ _ := mul_le_mul_of_nonneg_right (inv_anti₀ hS hc) (integral_nonneg hg₀)

/-- A spatial square envelope for the tails yields the bin square estimate. The first
term integrates the active prefixes using their affine Jacobians. The second term
allows a uniform error from the other prefixes. -/
theorem refined_active_prefix_bin_square {ι : Type*} (I : Finset ι) {a b D M E S : ℝ}
    (hab : a ≤ b) (hD : 0 < D) (hM : 0 ≤ M) (hE : 0 ≤ E) (hS : 0 < S)
    (w slope shift : ι → ℝ) (hw : ∀ i ∈ I, 0 ≤ w i) (hW : ∑ i ∈ I, w i ≤ M)
    (hs : ∀ i ∈ I, S ≤ |slope i|) {X d e : ℝ → ℝ} {H : ℝ → ℝ → ℝ} {G : ℝ → ℝ}
    (hG : Integrable G) (hG₀ : ∀ x, 0 ≤ G x)
    (hX : AEMeasurable X (volume.restrict (Ioc a b)))
    (hbin : ∀ z ∈ Ioc a b, D ≤ d z ∧ |e z| ≤ E ∧
      X z = ((∑ i ∈ I, w i * H z (slope i*z+shift i)) + e z) / d z ∧
      ∀ i ∈ I, (H z (slope i*z+shift i))^2 ≤ G (slope i*z+shift i)) :
    refinedTest (volume.restrict (Ioc a b)) (fun z => X z^2)
      (2*(M/D)^2*(S⁻¹*∫ x, G x) + 2*(E/D)^2*(b-a)) := by
  let F := fun z => ∑ i ∈ I, w i * G (slope i*z+shift i)
  let C := 2*M/D^2
  let B := 2*(E/D)^2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hF₀ (z) : 0 ≤ F z := sum_nonneg (fun i hi => mul_nonneg (hw i hi) (hG₀ _))
  have hi (i) (hi : i ∈ I) :=
    refined_affine_integral hG hG₀ a b (slope i) (shift i) S hS (hs i hi)
  have hF : IntegrableOn F (Ioc a b) :=
    integrable_finsetSum I (fun i hi' => (hi i hi').1.const_mul (w i))
  have hB : Integrable (fun z => C*F z+B) (volume.restrict (Ioc a b)) :=
    (hF.const_mul C).add (integrable_const B)
  have hx (z) (hz : z ∈ Ioc a b) : X z^2 ≤ C*F z+B := by
    obtain ⟨hd,he,hx,hJ⟩ := hbin z hz
    let Y := ∑ i ∈ I, w i * H z (slope i*z+shift i)
    have hY : Y^2 ≤ M*F z := by
      have h := sum_sq_le_sum_mul_sum_of_sq_le_mul I hw
        (fun i hi' => mul_nonneg (hw i hi') (hG₀ (slope i*z+shift i)))
        (r := fun i => w i * H z (slope i*z+shift i))
        (fun i hi' => by
          rw [mul_pow, ← mul_assoc]
          simpa only [pow_two] using mul_le_mul_of_nonneg_left (hJ i hi') (sq_nonneg (w i)))
      exact h.trans (mul_le_mul_of_nonneg_right hW (hF₀ z))
    have hE' : e z^2 ≤ E^2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (e z)) he 2
    have hdd := hD.trans_le hd
    rw [hx,div_pow]
    change ((Y+e z)^2)/(d z)^2 ≤ _
    calc
      _ ≤ ((Y+e z)^2)/D^2 :=
        div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (pow_le_pow_left₀ hD.le hd 2)
      _ ≤ (2*(M*F z)+2*E^2)/D^2 := by
        apply div_le_div_of_nonneg_right _ (sq_nonneg _)
        nlinarith [sq_nonneg (Y-e z)]
      _ = _ := by dsimp [C,B]; ring
  have hx' : ∀ᵐ z ∂(volume.restrict (Ioc a b)), X z^2 ≤ C*F z+B :=
    (ae_restrict_mem measurableSet_Ioc).mono hx
  have hXI : Integrable (fun z => X z^2) (volume.restrict (Ioc a b)) :=
    hB.mono' (hX.pow_const 2).aestronglyMeasurable
      (hx'.mono fun z hz => by simpa [abs_of_nonneg (sq_nonneg (X z))] using hz)
  have hFbound : (∫ z in Ioc a b, F z) ≤ M*(S⁻¹*∫ x, G x) := by
    change (∫ z in Ioc a b, ∑ i ∈ I, w i * G (slope i*z+shift i)) ≤ _
    rw [integral_finsetSum I (fun i hi' => (hi i hi').1.const_mul (w i))]
    simp only [integral_const_mul]
    calc
      _ ≤ ∑ i ∈ I, w i * (S⁻¹*∫ x, G x) :=
        sum_le_sum fun i hi' => mul_le_mul_of_nonneg_left (hi i hi').2 (hw i hi')
      _ = (∑ i ∈ I,w i)*(S⁻¹*∫ x, G x) := (sum_mul ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hW (mul_nonneg (by positivity) (integral_nonneg hG₀))
  refine ⟨hXI,(integral_mono_ae hXI hB hx').trans ?_⟩
  rw [integral_add (hF.const_mul C) (integrable_const B),integral_const_mul,integral_const,
    smul_eq_mul, measureReal_restrict_apply_univ,Real.volume_real_Ioc_of_le hab]
  calc
    _ ≤ C*(M*(S⁻¹*∫ x, G x))+(b-a)*B := add_le_add (mul_le_mul_of_nonneg_left hFbound hC) le_rfl
    _ = _ := by dsimp [C,B]; ring

end Favard
