import Favard.CorrelatedPlanarBands
import Favard.LaggedTilt
import Mathlib.Algebra.Order.Chebyshev

/-! The delayed archive's reflected pair-digit law satisfies the hypotheses
of the correlated planar estimate at every real tilt. -/
noncomputable section
open MeasureTheory Set Finset
namespace Favard.CorrelatedPlanar

set_option maxHeartbeats 1200000

def laggedLaw (h : ℝ) : Law := fun _ d => laggedTiltProb h d.1 d.2

theorem laggedLaw_probability (h : ℝ) : Probability (laggedLaw h) := by
  refine ⟨fun _ d => (laggedTiltProb_pos h d.1 d.2).le,fun _ => ?_⟩
  simpa only [laggedLaw,Fintype.sum_prod_type] using laggedTiltProb_sum h

theorem laggedLaw_reflect (h : ℝ) (n : ℕ) (d : Digit) :
    laggedLaw h n (d.1.rev,d.2.rev) = laggedLaw h n d := by
  obtain ⟨i,j⟩ := d
  fin_cases i <;> fin_cases j <;> norm_num [laggedLaw,laggedTiltProb,laggedTiltWeight,
    laggedFlatProb,laggedFlatWeight,laggedIndependentProb,laggedPi,Fin.rev]

theorem laggedLaw_collision (h : ℝ) (n : ℕ) :
    collision (laggedLaw h) n = (∑ d : Digit, (laggedTiltProb h d.1 d.2)^2)^n := by
  simp only [collision,laggedLaw,Finset.prod_const,Finset.card_range]

theorem one_ninth_le_single_collision {p : Digit → ℝ} (h : ∑ d, p d = 1) :
    (1/9:ℝ) ≤ ∑ d, (p d)^2 := by
  have hC := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset Digit)) (f := p)
  rw [h] at hC
  have hCard : (Finset.univ : Finset Digit).card = 9 := by decide
  rw [hCard] at hC
  norm_num at hC
  linarith only [hC]

/-- The archive's delayed tilted law, with arbitrary real tilt. No
bounded-comparison certificate is required for this period estimate. -/
theorem laggedLaw_jet_rectangle (h : ℝ) {j n : ℕ} (hjn : j ≤ n) {S : ℝ}
    (hS : (4:ℝ)^j ≤ S) (a b : ℝ) :
    (∫ x in a..a+S, ∫ y in b..b+S, jetEnergy (laggedLaw h) n x y) ≤
      (2+4*(2*Real.pi)^2)*(4*S^2*(1+2*(2*Real.pi)^2)) *
        (∑ d : Digit, (laggedTiltProb h d.1 d.2)^2)^j := by
  simpa only [laggedLaw_collision] using jetEnergy_rectangle (laggedLaw_probability h) hjn hS a b

end Favard.CorrelatedPlanar
