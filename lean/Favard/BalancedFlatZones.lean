import Favard.BalancedFlatCover
import Favard.BalancedFlatReplay

/-! The two rational-to-exponential comparisons in section 1a. -/

namespace Favard.BalancedRows

open MeasureTheory Filter

theorem exp_neg_le_quadratic {η : ℝ} (h : 0 ≤ η) :
    Real.exp (-η) ≤ 1-η+η^2/2 := by
  have hq : 0 ≤ 1-η+η^2/2 := by nlinarith [sq_nonneg (η-1)]
  rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
  calc
    1 ≤ (1-η+η^2/2)*(1+η+η^2/2) := by nlinarith [sq_nonneg (η^2)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.quadratic_le_exp_of_nonneg h) hq

def Zones (η : ℝ) (p : ℕ) : Prop :=
  (η = 331/1000000 ∧ p = 330) ∨ (η = 1802/1000000 ∧ p = 1800)

theorem zone_comparison {η : ℝ} {p : ℕ} (h : Zones η p) :
    Real.exp (-η) ≤ 1-(p:ℝ)/1000000 ∧ 1+(p:ℝ)/1000000 ≤ Real.exp η := by
  have h₀ : 0 ≤ η := by rcases h with ⟨rfl,_⟩|⟨rfl,_⟩ <;> norm_num
  refine ⟨(exp_neg_le_quadratic h₀).trans ?_, le_trans ?_ (Real.add_one_le_exp η)⟩ <;>
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num

theorem replay_zone_exp (r : Row) (h : replay r = true)
    (hR : 0 < r.R) (he : r.R % 2 = 0) {δ η : ℝ} (hη : Zones η r.ppm)
    (hδ : (r.a:ℝ) ≤ r.R*δ ∧ (r.R:ℝ)*δ ≤ r.b) (h₀ : 0 ≤ δ) (h₁ : δ ≤ 19/92160) :
    ∃ glo ghi : ℝ → ℝ, (∀ x, 0 ≤ glo x ∧ 0 ≤ ghi x) ∧
      (∀ x, glo (-x) = glo x ∧ ghi (-x) = ghi x) ∧
      (∀ x, 1 ≤ |x| → glo x = 0 ∧ ghi x = 0) ∧
      ∀ᵐ x : ℝ, Real.exp (-η)*glo x ≤ flatOperator δ glo x ∧
        flatOperator δ ghi x ≤ Real.exp η*ghi x := by
  have hppm : r.ppm ≤ 1000000 := by rcases hη with ⟨_, hp⟩|⟨_, hp⟩ <;> rw [hp] <;> decide
  let vlo := ordinate (witness r false)
  let vhi := ordinate (witness r true)
  refine ⟨stepProfile r.R vlo, stepProfile r.R vhi,
    fun x => ⟨stepProfile_nonneg .., stepProfile_nonneg ..⟩,
    fun x => ⟨stepProfile_even .., stepProfile_even ..⟩,
    fun x hx => ⟨stepProfile_zero _ hx, stepProfile_zero _ hx⟩, ?_⟩
  have hab := replay_sound r h hR he hppm hδ (by linarith) (by linarith)
  have hc := zone_comparison hη
  filter_upwards [hab] with x hx
  exact ⟨(mul_le_mul_of_nonneg_right hc.1 (stepProfile_nonneg ..)).trans hx.1,
    hx.2.trans (mul_le_mul_of_nonneg_right hc.2 (stepProfile_nonneg ..))⟩

end Favard.BalancedRows
