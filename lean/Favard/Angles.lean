import Favard.Basic

/-! Reduction of the angular mean to the slope integral on the first octant. -/

noncomputable section
open MeasureTheory Real

namespace Favard

private theorem integral_of_reflection (f : ℝ → ℝ) (d : ℝ) (hc : Continuous f)
    (hs : ∀ x, f (d - x) = f x) :
    (∫ x in (0 : ℝ)..d, f x) = 2 * ∫ x in (0 : ℝ)..d / 2, f x := by
  have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := d / 2) f d
  simp only [hs, sub_zero, show d - d / 2 = d / 2 by ring] at h
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 (d / 2)) (hc.intervalIntegrable (d / 2) d), ← h, two_mul]

private theorem weight_eq_jacobian (t : ℝ) :
    weight t = (1 / √(1 + t ^ 2)) * (1 / (1 + t ^ 2)) := by
  have hp : 0 < 1 + t ^ 2 := by positivity
  rw [weight, show -(3 : ℝ) / 2 = -(1 / 2) + -1 by norm_num, Real.rpow_add hp,
    Real.rpow_neg hp.le, Real.rpow_neg hp.le, Real.rpow_one, Real.sqrt_eq_rpow]
  simp only [one_div]

private theorem angle_arctan_mul_deriv (n : ℕ)
    (hscale : ∀ r a b : ℝ, 0 ≤ r → projLength n (r * a) (r * b) = r * projLength n a b)
    (t : ℝ) :
    angleLength n (arctan t) * (1 / (1 + t ^ 2)) = slopeLength n t * weight t := by
  have hs := hscale (1 / √(1 + t ^ 2)) 1 t (by positivity)
  rw [mul_one, show 1 / √(1 + t ^ 2) * t = t / √(1 + t ^ 2) by ring] at hs
  rw [angleLength, cos_arctan, sin_arctan, hs, slopeLength, weight_eq_jacobian]
  ring

/-- Reflection in the coordinate axes and diagonal gives four equal integrals.
On the first octant substitute θ = arctan t. -/
theorem favardLength_eq_slope (n : ℕ)
    (hc : Continuous (fun p : ℝ × ℝ => projLength n p.1 p.2))
    (hswap : ∀ a b : ℝ, projLength n a b = projLength n b a)
    (hneg : ∀ a b : ℝ, projLength n (-a) b = projLength n a b)
    (hscale : ∀ r a b : ℝ, 0 ≤ r → projLength n (r * a) (r * b) = r * projLength n a b) :
    favardLength n = 4 / Real.pi * ∫ t in (0 : ℝ)..1, slopeLength n t * weight t := by
  have ha : Continuous (angleLength n) := by
    change Continuous ((fun p : ℝ × ℝ => projLength n p.1 p.2) ∘
      (fun x : ℝ => (cos x, sin x)))
    exact hc.comp (Real.continuous_cos.prodMk Real.continuous_sin)
  have hπ := integral_of_reflection (angleLength n) π ha (fun x => by
    rw [angleLength, angleLength, cos_pi_sub, sin_pi_sub, hneg])
  have hhalf := integral_of_reflection (angleLength n) (π / 2) ha (fun x => by
    rw [angleLength, angleLength, cos_pi_div_two_sub, sin_pi_div_two_sub, hswap])
  have hd : Continuous (fun x : ℝ => 1 / (1 + x ^ 2)) :=
    continuous_const.div (continuous_const.add (continuous_id.pow 2)) (fun x => by
      change (1 : ℝ) + x ^ 2 ≠ 0
      positivity)
  have hsub := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := 1)
    (f := arctan) (f' := fun x => 1 / (1 + x ^ 2))
    (fun x _ => Real.hasDerivAt_arctan x) hd.continuousOn ha
  simp only [Function.comp_apply, angle_arctan_mul_deriv n hscale, arctan_zero, arctan_one] at hsub
  rw [favardLength, hπ, hhalf, show π / 2 / 2 = π / 4 by ring, ← hsub]
  ring

end Favard
