import Favard.BalancedFlatCompactWitness
import Favard.BalancedHistoryTransfer

/-! The first-cell compact tests for the actual balanced history law. -/
namespace Favard.BalancedRows.FlatCompact

open Favard.BalancedSchedule

noncomputable section

theorem Q_eq_flatTransfer (δ : ℝ) (g : ℝ → ℝ) (x : ℝ) :
    Q δ g x = tiltTransfer (3/2-δ) 0 g x := by
  norm_num [Q,qp,tiltTransfer,tiltShift,tiltMass_zero,baseMass,Favard.transferStep,Fin.sum_univ_three]
  ring_nf

theorem exp_neg_upper (z : ℝ) (hz : 0≤z) : Real.exp (-z)≤1-z+z^2/2 := by
  have hq : 0≤1-z+z^2/2 := by nlinarith [sq_nonneg (z-1)]
  rw [Real.exp_neg,inv_eq_one_div,div_le_iff₀ (Real.exp_pos _)]
  calc
    1 ≤ (1-z+z^2/2)*(1+z+z^2/2) := by nlinarith [sq_nonneg (z^2)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.quadratic_le_exp_of_nonneg hz) hq

theorem first_cell_actual_lower {δ : ℝ} (h₀ : 0≤δ) (hδ : δ≤1/16777216) (x : ℝ) :
    Real.exp (-(331/1000000:ℝ))*lower x ≤ tiltTransfer (3/2-δ) 0 lower x := by
  rw [← Q_eq_flatTransfer]
  have h' : δ≤width := by norm_num [width] at *; exact hδ
  have hex := exp_neg_upper (331/1000000) (by norm_num)
  have he : (1-(331/1000000)+(331/1000000:ℝ)^2/2) ≤ 1-330/1000000 := by norm_num
  exact (mul_le_mul_of_nonneg_right (hex.trans he) (lower_nonneg x)).trans (first_cell_lower h₀ h' x)

theorem first_cell_actual_upper {δ : ℝ} (h₀ : 0≤δ) (hδ : δ≤1/16777216) (x : ℝ) :
    tiltTransfer (3/2-δ) 0 upper x ≤ Real.exp (331/1000000)*upper x := by
  rw [← Q_eq_flatTransfer]
  have h' : δ≤width := by norm_num [width] at *; exact hδ
  have hex : (1+330/1000000:ℝ) ≤ Real.exp (331/1000000) := by
    exact (show (1+330/1000000:ℝ) ≤ (331/1000000:ℝ)+1 by norm_num).trans
      (Real.add_one_le_exp _)
  exact (first_cell_upper h₀ h' x).trans (mul_le_mul_of_nonneg_right hex (upper_nonneg x))

/-- Both measurable tests on the full first production cell, with their
support, comparison, and pointwise operator bounds. -/
theorem first_cell_tests {δ : ℝ} (h₀ : 0≤δ) (hδ : δ≤1/16777216) :
    ∃ lo hi : ℝ → ℝ, Measurable lo ∧ Measurable hi ∧
      (∀ x, lo (-x)=lo x ∧ hi (-x)=hi x) ∧
      (∀ x, 0≤lo x ∧ lo x≤(4:ℝ)^20*triangle x) ∧
      (∀ x, |x|≤7/8 → 1/3≤lo x) ∧
      (∀ x, 0≤hi x ∧ hi x≤1) ∧
      (∀ x, |x|≤1 → (1/2:ℝ)^20≤hi x) ∧
      (∀ x, 1 < |x| → hi x=0) ∧
      ∀ x, Real.exp (-(331/1000000:ℝ))*lo x ≤ tiltTransfer (3/2-δ) 0 lo x ∧
        tiltTransfer (3/2-δ) 0 hi x ≤ Real.exp (331/1000000)*hi x :=
  ⟨lower,upper,measurable_lower,measurable_upper,
    (fun x => ⟨lower_even x,upper_even x⟩),
    (fun x => ⟨lower_nonneg x,lower_tent_bound x⟩),
    (fun _ hx => lower_ge_third hx),
    (fun x => ⟨upper_nonneg x,upper_le x⟩),
    (fun _ hx => upper_ge hx),
    (fun _ hx => upper_zero hx),
    (fun x => ⟨first_cell_actual_lower h₀ hδ x,first_cell_actual_upper h₀ hδ x⟩)⟩

end

end Favard.BalancedRows.FlatCompact

#print axioms Favard.BalancedRows.FlatCompact.first_cell_actual_lower
#print axioms Favard.BalancedRows.FlatCompact.first_cell_actual_upper
#print axioms Favard.BalancedRows.FlatCompact.first_cell_tests
