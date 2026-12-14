import Favard.DualPower17
import Mathlib.Algebra.BigOperators.Field

/-! Transfer a checked finite row sum to the normalized real dual sum. -/
namespace Favard.DualPower17

open scoped BigOperators

theorem weighted_term_le {C r p w : ℕ} {a : ℝ} (hC : 0 < C)
    (ha : 0 ≤ a) (hr : a ≤ (r:ℝ)/C) (hp : r^25 ≤ p^8*C^17) :
    (w:ℝ) * a^(25/8:ℝ) ≤ ((w*p:ℕ):ℝ)/C := by
  push_cast
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left
    ((Real.rpow_le_rpow ha hr (by norm_num)).trans (pow25_8_le_of_int hC hp))
    (by positivity)

theorem bounding_dual_sum {ι : Type*} [Fintype ι]
    (a : ι → ℝ) (n : ι → ℕ) {rho w : ℕ}
    (ha : ∀ d, a d ≤ (n d:ℝ)/1000000) (h : ∑ d, n d ≤ 160*rho*w) :
    (∑ d, a d)/16 ≤ (rho:ℝ)/100000 * (w:ℝ) := by
  have hh : (∑ d, (n d:ℝ)) ≤ 160*(rho:ℝ)*(w:ℝ) := by exact_mod_cast h
  have H : (∑ d, a d) ≤ (∑ d, (n d:ℝ))/1000000 := by
    rw [Finset.sum_div]
    exact Finset.sum_le_sum (fun d _ => ha d)
  calc
    (∑ d, a d)/16 ≤ ((∑ d, (n d:ℝ))/1000000)/16 := by gcongr
    _ ≤ (160*(rho:ℝ)*(w:ℝ)/1000000)/16 := by gcongr
    _ = (rho:ℝ)/100000*(w:ℝ) := by ring

end Favard.DualPower17
