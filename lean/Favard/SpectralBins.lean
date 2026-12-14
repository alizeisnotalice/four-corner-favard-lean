import Favard.PeriodBand
import Favard.UnitSobolev

/-! Uniform bounds for the sum of unit-interval suprema of the true finite
digit Fourier transforms, at a frequency scale truncated to the prefix depth. -/
noncomputable section
open MeasureTheory Finset
namespace Favard

private theorem sum_unit_integral {f : ℝ → ℝ} (hf : Continuous f) (a : ℝ) (N : ℕ) :
    (∑ i ∈ range N, ∫ x in (a+i)..(a+i+1), f x) = ∫ x in a..(a+N), f x := by
  simpa only [Nat.cast_zero, add_zero, Nat.cast_add, Nat.cast_one, ← add_assoc] using
    (intervalIntegral.sum_integral_adjacent_intervals (a := fun i : ℕ => a+i) (n := N)
      (fun _ _ => hf.intervalIntegrable _ _))

theorem digitFourier_unit_bins {j l N : ℕ} (hjl : j ≤ l) (hN : (4:ℝ)^j ≤ N) (a : ℝ) :
    (∑ i ∈ range N, unitSquareMax (digitFourier l) (a+i)) ≤
      4*(1+(2*Real.pi)^2)*N*(3/8:ℝ)^j := by
  have h₁ := digitFourier_band_energy j hN a
  have hc := continuous_digitFourier j
  have hd := continuous_deriv_digitFourier j
  have hdiff : Differentiable ℝ (digitFourier j) := fun s => (digitFourier_hasDerivAt j s).differentiableAt
  calc
    _ ≤ ∑ i ∈ range N, 2*((∫ x in (a+i)..(a+i+1), ‖digitFourier j x‖^2) +
        (∫ x in (a+i)..(a+i+1), ‖deriv (digitFourier j) x‖^2)) := by
      apply sum_le_sum
      intro i _
      exact (unitSquareMax_mono _ hc (fun s _ => digitFourier_truncate hjl s)).trans
        (unitSquareMax_le_integral _ hdiff hd _)
    _ ≤ _ := by
      rw [← mul_sum, sum_add_distrib, sum_unit_integral (f := fun x => ‖digitFourier j x‖^2)
        (hc.norm.pow 2), sum_unit_integral (f := fun x => ‖deriv (digitFourier j) x‖^2) (hd.norm.pow 2)]
      linarith only [h₁.1,h₁.2]

/-- The exact scale choice for a row of N consecutive unit bins. -/
theorem digitFourier_unit_bins_truncated (l N : ℕ) (hN : 0 < N) (a : ℝ) :
    (∑ i ∈ range N, unitSquareMax (digitFourier l) (a+i)) ≤
      4*(1+(2*Real.pi)^2)*N*(3/8:ℝ)^min l (Nat.log 4 N) := by
  apply digitFourier_unit_bins (min_le_left _ _)
  exact_mod_cast (show 4^min l (Nat.log 4 N) ≤ N from
    (Nat.pow_le_pow_right (by decide : 0 < 4) (min_le_right _ _)).trans (Nat.pow_log_le_self _ hN.ne'))

end Favard
