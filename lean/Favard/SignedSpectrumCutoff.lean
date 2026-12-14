import Favard.SignedSpectrum
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Exact finite-frequency tail cost at the smoothing scale used for signed triples. -/
noncomputable section
open MeasureTheory Set Filter
namespace Favard

def signedMollifierRadius (T : ℝ) : ℝ := T^(-1/64:ℝ)
def signedFrequencyRadius (T : ℝ) : ℝ := T^(33/32:ℝ)

private theorem signed_one_sided_tail {T C : ℝ} (hT : 1 ≤ T) (hC : 0 ≤ C)
    (f : ℝ → ℝ) (hf : ∀ x, 0 ≤ f x)
    (h : ∀ x ∈ Ioi (signedFrequencyRadius T), f x ≤ C*(T/(signedMollifierRadius T*x))^160) :
    (∫ x in Ioi (signedFrequencyRadius T), f x) ≤ C*T^(-1:ℝ)/159 := by
  have ht : 0 < T := by linarith
  let u := signedMollifierRadius T
  let R := signedFrequencyRadius T
  have hu : 0 < u := by dsimp [u,signedMollifierRadius]; positivity
  have hR : 0 < R := by dsimp [R,signedFrequencyRadius]; positivity
  let K := C*(T/u)^160
  have hdom (x : ℝ) (hx : x ∈ Ioi R) : f x ≤ K*x^(-160:ℝ) := by
    refine (h x hx).trans_eq ?_
    rw [show (-160:ℝ) = -(160:ℝ) by norm_num,Real.rpow_neg (hR.le.trans hx.le),
      ← Nat.cast_ofNat (R := ℝ) (n := 160), Real.rpow_natCast]
    change C*(T/(u*x))^160 = C*(T/u)^160*(x^160)⁻¹
    rw [div_mul_eq_div_div,div_pow,div_eq_mul_inv,mul_assoc]
  have hint := (integrableOn_Ioi_rpow_of_lt (by norm_num : (-160:ℝ) < -1) hR).const_mul K
  have hh := integral_mono_of_nonneg (μ := volume.restrict (Ioi R))
    (ae_of_all _ hf) hint (ae_restrict_of_forall_mem measurableSet_Ioi hdom)
  change (∫ x in Ioi R, f x) ≤ ∫ x in Ioi R, K*x^(-160:ℝ) at hh
  rw [integral_const_mul,integral_Ioi_rpow_of_lt (by norm_num) hR] at hh
  have he : (T/u)^160*R^(-159:ℝ) = T^(-47/32:ℝ) := by
    have heT : T/u = T^(65/64:ℝ) := by
      dsimp [u,signedMollifierRadius]
      rw [show (65/64:ℝ) = 1-(-1/64) by norm_num,Real.rpow_sub ht,Real.rpow_one]
    dsimp [R,signedFrequencyRadius]
    rw [heT,← Real.rpow_mul_natCast ht.le,← Real.rpow_mul ht.le,← Real.rpow_add ht]
    norm_num
  have hrel := Real.rpow_le_rpow_of_exponent_le hT (by norm_num : (-47/32:ℝ) ≤ -1)
  have hx := mul_le_mul_of_nonneg_left (he.le.trans hrel) hC
  dsimp only [K] at hh
  change (∫ x in Ioi R, f x) ≤ _
  norm_num at hh hx ⊢
  linarith only [hh,hx]

/-- Both half-lines beyond the finite law's cutoff only use a 160th-order
bound for the scaled test. No regularity of the law is required. -/
theorem signed_high_frequency_tail {T C : ℝ} (hT : 1 ≤ T) (hC : 0 ≤ C)
    {F : ℝ → ℂ} (hi : IntegrableOn (fun x => ‖F x‖) (Icc (-signedFrequencyRadius T) (signedFrequencyRadius T))ᶜ)
    (h : ∀ x, signedFrequencyRadius T < |x| → ‖F x‖ ≤ C*(T/(signedMollifierRadius T*|x|))^160) :
    (∫ x in (Icc (-signedFrequencyRadius T) (signedFrequencyRadius T))ᶜ, ‖F x‖) ≤ 2*C*T⁻¹/159 := by
  let R := signedFrequencyRadius T
  have hR : 0 < R := by dsimp [R,signedFrequencyRadius]; positivity
  have hp := signed_one_sided_tail hT hC (fun x => ‖F x‖) (fun _ => norm_nonneg _) (fun x hx => by
    have hx₀ := hR.trans hx
    simpa only [abs_of_pos hx₀] using h x (by simpa only [mem_Ioi,abs_of_pos hx₀] using hx))
  have hn := signed_one_sided_tail hT hC (fun x => ‖F (-x)‖) (fun _ => norm_nonneg _) (fun x hx => by
    have hx₀ := hR.trans hx
    simpa only [abs_neg,abs_of_pos hx₀] using h (-x) (by simpa only [mem_Ioi,abs_neg,abs_of_pos hx₀] using hx))
  rw [integral_comp_neg_Ioi (f := fun x => ‖F x‖),integral_Iic_eq_integral_Iio] at hn
  change (∫ x in (Icc (-R) R)ᶜ, ‖F x‖) ≤ _
  change IntegrableOn _ (Icc (-R) R)ᶜ at hi
  have he : (Icc (-R) R)ᶜ = Iio (-R) ∪ Ioi R := by
    ext x
    change (¬ (-R ≤ x ∧ x ≤ R)) ↔ x < -R ∨ R < x
    simp only [not_and_or,not_le]
  rw [he] at hi ⊢
  rw [setIntegral_union (Set.disjoint_left.mpr (by intro x hx hx'; exact (not_lt.mpr (by linarith : -R ≤ R)) (hx'.trans hx)))
    measurableSet_Ioi (hi.mono_set subset_union_left) (hi.mono_set subset_union_right)]
  rw [Real.rpow_neg_one] at hp hn
  linarith only [hp,hn]

end Favard
#print axioms Favard.signed_high_frequency_tail
