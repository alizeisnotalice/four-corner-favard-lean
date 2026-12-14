import Favard.Basic

/-! The finite matrix estimate used to sum the signed covariance bounds. -/
open Finset
namespace Favard

/-- The quadratic form of a real symmetric matrix is bounded by its
uniform absolute row sum times the sum of squared coefficients. -/
theorem symmetric_quadratic_le_row_sum {ι : Type*} [Fintype ι]
    (A : ι → ι → ℝ) (hA : ∀ i j, A i j = A j i) (c : ι → ℝ)
    {K : ℝ} (hK : ∀ i, ∑ j, |A i j| ≤ K) :
    |∑ i, ∑ j, c i*c j*A i j| ≤ K*∑ i, (c i)^2 := by
  classical
  have habs (x y : ℝ) : |x*y| ≤ (x^2+y^2)/2 := by
    rw [abs_mul]
    nlinarith only [sq_nonneg (|x|-|y|), sq_abs x, sq_abs y]
  have hswap : (∑ i, ∑ j, (c j)^2*|A i j|) = ∑ i, ∑ j, (c i)^2*|A i j| := by
    rw [Finset.sum_comm]
    exact sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => by rw [hA j i]))
  have hcols : (∑ i, ∑ j, ((c i)^2+(c j)^2)/2*|A i j|) =
      ∑ i, (c i)^2*(∑ j,|A i j|) := by
    calc
      _ = (1/2:ℝ) * (∑ i, ∑ j, ((c i)^2*|A i j|+(c j)^2*|A i j|)) := by
        simp_rw [Finset.mul_sum]
        exact sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => by ring))
      _ = _ := by
        simp_rw [Finset.sum_add_distrib]
        rw [hswap]
        simp_rw [Finset.mul_sum]
        ring
  calc
    _ ≤ ∑ i, ∑ j, |c i*c j*A i j| := by
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        (sum_le_sum (fun i _ => Finset.abs_sum_le_sum_abs _ _))
    _ ≤ ∑ i, ∑ j, ((c i)^2+(c j)^2)/2*|A i j| := by
      refine sum_le_sum (fun i _ => sum_le_sum (fun j _ => ?_))
      rw [abs_mul (c i*c j)]
      exact mul_le_mul_of_nonneg_right (habs _ _) (abs_nonneg _)
    _ = _ := hcols
    _ ≤ _ := by
      rw [Finset.mul_sum]
      exact sum_le_sum (fun i _ => by
        rw [mul_comm K]; exact mul_le_mul_of_nonneg_left (hK i) (sq_nonneg _))

end Favard
