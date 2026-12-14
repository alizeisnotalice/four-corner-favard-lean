import Favard.ReciprocalIntegral
import Mathlib.Analysis.SpecificLimits.Normed

/-! Scalar summation for the exterior reciprocal-variation bootstrap. -/
noncomputable section
open Set MeasureTheory Filter Finset
namespace Favard

/-- Discrete Gronwall for a nonnegative sequence controlled by a summable multiplier
of its complete preceding mass. No a priori bound on the partial sums is required. -/
theorem reciprocal_discrete_gronwall {B c : ℕ → ℝ} (hn : ∀ k, 0 ≤ B k) (hc : ∀ k, 0 ≤ c k)
    (hs : Summable c) (hstep : ∀ k, B k ≤ c k * (1+∑ j ∈ range k, B j)) : Summable B := by
  have hbound (k : ℕ) : 1+∑ j ∈ range k, B j ≤ ∏ j ∈ range k, (1+c j) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, prod_range_succ]
      calc
        _ ≤ (1+∑ j ∈ range k, B j)*(1+c k) := by nlinarith only [hstep k]
        _ ≤ _ := mul_le_mul_of_nonneg_right ih (by linarith [hc k])
  have hunif (k : ℕ) : 1+∑ j ∈ range k, B j ≤ Real.exp (∑' i, c i) :=
    (hbound k).trans ((Real.prod_one_add_le_exp_sum _ hc).trans (Real.exp_le_exp.mpr
      (hs.sum_le_tsum _ (fun i _ => hc i))))
  exact .of_nonneg_of_le hn (fun k => (hstep k).trans (mul_le_mul_of_nonneg_left (hunif k) (hc k))) (hs.mul_right _)

/-- A polynomial factor at the two consecutive indices of a half-depth block is summable
against its strictly decreasing geometric multiplier. -/
theorem summable_poly_half_geometric (d : ℕ) {η : ℝ} (hη : 0 < η) (hη' : η < 1) :
    Summable (fun k : ℕ => ((k:ℝ)+1)^d * η^(k/2)) := by
  have h₁ := summable_pow_mul_geometric_of_norm_lt_one d (by simpa [Real.norm_of_nonneg hη.le] using hη' : ‖η‖ < 1)
  have h₂ : Summable (fun k : ℕ => ((k:ℝ)+1)^d * η^k) := by
    have hshift := (summable_nat_add_iff (f := fun k : ℕ => (k:ℝ)^d * η^k) 1).mpr h₁
    convert! hshift.mul_right η⁻¹ using 1
    ext k; push_cast; rw [pow_succ]; field_simp
  apply Summable.even_add_odd
  · apply Summable.of_nonneg_of_le (fun _ => by positivity) _ (h₂.mul_left (2^d))
    intro k; simp only [Nat.mul_div_cancel_left k (by decide : 0 < 2), Nat.cast_mul, Nat.cast_ofNat]
    rw [← mul_assoc, ← mul_pow]; gcongr; linarith
  · apply Summable.of_nonneg_of_le (fun _ => by positivity) _ (h₂.mul_left (2^d))
    intro k; rw [show (2*k+1)/2 = k by omega]
    push_cast; rw [← mul_assoc, ← mul_pow]; ring_nf; exact le_rfl

/-- The p=2 certificate multiplier is strictly below one with the actual rational input. -/
def exteriorMomentBase : ℝ := (9/16:ℝ)^(1/4:ℝ)*(2309/2000)

theorem exteriorMomentBase_mem : 0 < exteriorMomentBase ∧ exteriorMomentBase < 1 := by
  unfold exteriorMomentBase
  refine ⟨by positivity, ?_⟩
  apply lt_of_not_ge; intro h
  have h₄ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) h 4
  rw [one_pow, mul_pow, ← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 9/16)] at h₄
  norm_num at h₄

/-- Applied directly to the unnormalized actual reciprocal costs of an exterior interval.
The geometric half-depth recurrence is the p=2 conclusion of fractional-reciprocal (7). -/
theorem summable_recipCost_of_exterior_recurrence {a b C : ℝ} (hab : a ≤ b) (hC : 0 ≤ C) (d : ℕ)
    (hstep : ∀ k : ℕ, 1 ≤ k → (∫ t in a..b, recipCost t k) ≤
      C*((k:ℝ)+1)^d*exteriorMomentBase^(k/2)*(1+∑ j ∈ range k, ∫ t in a..b, recipCost t j)) :
    Summable (fun k : ℕ => ∫ t in a..b, recipCost t k) := by
  let B (k : ℕ) := ∫ t in a..b, recipCost t k
  let c (k : ℕ) := C*(((k:ℝ)+1)^d*exteriorMomentBase^(k/2)) + (if k=0 then B 0 else 0)
  have hB (k : ℕ) : 0 ≤ B k := intervalIntegral.integral_nonneg_of_forall hab (fun t => recipCost_nonneg t k)
  have hc (k : ℕ) : 0 ≤ c k := add_nonneg (mul_nonneg hC (mul_nonneg (by positivity)
    (pow_nonneg exteriorMomentBase_mem.1.le _))) (by split <;> simp [hB])
  have hs : Summable c := ((summable_poly_half_geometric d exteriorMomentBase_mem.1 exteriorMomentBase_mem.2).mul_left C).add
    (summable_of_ne_finset_zero (s := {0}) (fun i hi => by simp_all))
  apply reciprocal_discrete_gronwall hB hc hs
  intro k; by_cases hk : k=0
  · subst k; simp [c]; linarith
  · simpa [c, hk, ← mul_assoc, B] using hstep k (Nat.one_le_iff_ne_zero.mpr hk)

end Favard
