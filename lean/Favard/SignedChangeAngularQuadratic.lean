import Favard.SignedChangeQuadratic
import Favard.SignedCovarianceSchur

/-! The coefficient-weighted signed-increment estimate and the full-shell
normalization of its leading term. -/
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators
namespace Favard

set_option maxHeartbeats 1200000

/-- The angular mean of the leading diagonal on the full p shell. -/
theorem angularSignedDiagonal_fullShell_one {b : ℝ} (hb : 0 < b) :
    (∫ p in Ioc b (2*b), 2*p)/b = 3*b := by
  have hderiv (x : ℝ) : HasDerivAt (fun y : ℝ => y^2) (2*x) x := by
    simpa using hasDerivAt_pow 2 x
  have hint : IntervalIntegrable (fun x : ℝ => 2*x) volume b (2*b) :=
    (show Continuous (fun x : ℝ => 2*x) by fun_prop).intervalIntegrable _ _
  rw [← intervalIntegral.integral_of_le (show b ≤ 2*b by linarith),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x) hint]
  field_simp <;> ring

/-- Signed-increments (2), uniformly for finite deterministic coefficient
families on every subinterval of the shell, with its original divisor. -/
theorem angularSignedChange_quadratic_bound (n : ℕ) (a : ℕ → ℝ) {u v b : ℝ}
    (hb : 0 < b) (hb' : b ≤ 1/8) (hu : b ≤ u) (huv : u ≤ v) (hv : v ≤ 2*b)
    {g : ℝ → ℝ} (hg : Measurable g) (hgI : ∀ p ∈ Ioc u v, |g p| ≤ 1)
    (hLip : ∀ x ∈ Ioc u v, ∀ y ∈ Ioc u v, |g x-g y| ≤ |x-y|/b) :
    |(∫ p in Ioc u v, g p*(∫ x, (∑ i ∈ Finset.range n, a i*signedChange i (signedSlope p) x)^2))/b -
      ((∫ p in Ioc u v, 2*p*g p)/b)*(∑ i ∈ Finset.range n, (a i)^2)| ≤
      (475000000*b^2)*(∑ i ∈ Finset.range n, (a i)^2) := by
  let D := (∫ p in Ioc u v, 2*p*g p)/b
  let C (i j : ℕ) := angularSignedCovariance i j b u v g
  let A (i j : ℕ) := C i j - if i=j then D else 0
  let F := Finset.range n
  have hs (i j : Fin n) : A i j = A j i := by
    unfold A C
    rw [angularSignedCovariance_comm i j b u v g]
    by_cases h : (i:ℕ) = j
    · simp only [if_pos h,if_pos h.symm]
    · simp only [if_neg h,if_neg (Ne.symm h)]
  have hrow (i : Fin n) : (∑ j : Fin n, |A i j|) ≤ 475000000*b^2 := by
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => |A i j|)]
    exact angularSignedCovariance_row_bound n i i.isLt hb hb' hu huv hv hg hgI hLip
  have h := symmetric_quadratic_le_row_sum (fun i j : Fin n => A i j) hs
    (fun i : Fin n => a i) hrow
  have hrange : |∑ i ∈ F, ∑ j ∈ F, a i*a j*A i j| ≤ (475000000*b^2)*(∑ i ∈ F, (a i)^2) := by
    have he (i : ℕ) : (∑ j : Fin n, a i*a j*A i j) = ∑ j ∈ F, a i*a j*A i j :=
      Fin.sum_univ_eq_sum_range (fun j : ℕ => a i*a j*A i j) n
    simp only [he,Fin.sum_univ_eq_sum_range (fun i : ℕ => ∑ j ∈ F, a i*a j*A i j),
      Fin.sum_univ_eq_sum_range (fun i : ℕ => (a i)^2)] at h
    exact h
  have hd (i : ℕ) (hi : i ∈ F) : (∑ j ∈ F, a i*a j*(if i=j then D else 0)) = D*(a i)^2 := by
    rw [Finset.sum_eq_single i]
    · simp only [if_true]
      ring
    · intro j _ hne
      rw [if_neg hne.symm,mul_zero]
    · exact fun h => (h hi).elim
  have he : (∑ i ∈ F, ∑ j ∈ F, a i*a j*A i j) =
      (∑ i ∈ F, ∑ j ∈ F, (a i*a j)*C i j) - D*(∑ i ∈ F, (a i)^2) := by
    simp only [A,mul_sub,Finset.sum_sub_distrib]
    rw [Finset.sum_congr rfl hd,Finset.mul_sum]
  rw [angularSignedChange_quadratic_identity n a (hb.le.trans hu) (by linarith only [hv,hb']) hg hgI]
  change |(∑ i ∈ F, ∑ j ∈ F, (a i*a j)*C i j)-D*(∑ i ∈ F, (a i)^2)| ≤ _
  rw [← he]
  exact hrange

/-- Unweighted diagonal part of signed-increments (1). -/
theorem angularSignedCovariance_fullShell_diag (i : ℕ) {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1/8) :
    |angularSignedCovariance i i b b (2*b) (fun _ => 1) - 3*b| ≤ 600000000*b^3 := by
  have h := angularSignedCovariance_diag i hb hb' le_rfl (by linarith) le_rfl
    (g := fun _ => 1) measurable_const (fun _ _ => by norm_num) (fun x _ y _ => by
      simp only [sub_self,abs_zero]
      exact div_nonneg (abs_nonneg _) hb.le)
  simpa only [mul_one,angularSignedDiagonal_fullShell_one hb] using h

end Favard
