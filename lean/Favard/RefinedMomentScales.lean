import Favard.RefinedMomentInterpolation

/-! Optimization of the early and late mixed-moment bases at every prefix index. -/
noncomputable section
namespace Favard

def refinedInverseQuota (P : ℝ) (m i : ℕ) : ℝ :=
  P * refinedRho^(m-i) * ((3/2:ℝ)^(refinedR-21/20))^i

theorem refined_early_scale {m i : ℕ} (hi : i ≤ m) {P V : ℝ} (hP : 1 ≤ P) (hV : 1 ≤ V) :
    (refinedRho^m)^(1-refinedH) *
      ((refinedTau^m)^refinedB * (refinedInverseQuota P m i)^refinedA * V^(1-refinedA-refinedB))
        ≤ P*V*refinedK1^m := by
  let U := (3/2:ℝ)^(refinedR-21/20)
  let M := max (refinedRho^refinedA) ((3/2:ℝ)^(1/165:ℝ))
  have hU : 0 < U := by dsimp [U]; positivity
  have hP' : P^refinedA ≤ P := by simpa using Real.rpow_le_rpow_of_exponent_le hP (by norm_num [refinedA] : refinedA≤1)
  have hV' : V^(1-refinedA-refinedB) ≤ V := by simpa using Real.rpow_le_rpow_of_exponent_le hV (by norm_num [refinedA,refinedB] : 1-refinedA-refinedB≤1)
  have hUI : U^refinedA = (3/2:ℝ)^(1/165:ℝ) := by
    dsimp [U]; rw [← Real.rpow_mul (by norm_num)]; norm_num [refinedR,refinedA]
  have hbase : (refinedRho^refinedA)^(m-i)*(U^refinedA)^i ≤ M^m := by
    rw [←Nat.sub_add_cancel hi,pow_add]; rw [Nat.add_sub_cancel]
    apply mul_le_mul (pow_le_pow_left₀ (by positivity) (le_max_left _ _) _)
      (pow_le_pow_left₀ (by positivity) (hUI.le.trans (le_max_right _ _)) _) (by positivity) (by positivity)
  have hQ : (refinedInverseQuota P m i)^refinedA ≤ P*M^m := by
    unfold refinedInverseQuota; change (P*refinedRho^(m-i)*U^i)^refinedA ≤ _
    rw [Real.mul_rpow (by positivity) (by positivity),Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_pow_comm (by norm_num : 0≤refinedRho),←Real.rpow_pow_comm hU.le,mul_assoc]
    exact mul_le_mul hP' hbase (by positivity) (by positivity)
  rw [←Real.rpow_pow_comm (by norm_num : 0≤refinedRho),←Real.rpow_pow_comm (by norm_num : 0≤refinedTau)]
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left hQ (by positivity)) hV'
      (by positivity) (by dsimp [M]; positivity)) (by positivity))
  apply le_of_eq; unfold refinedK1; change _ = P*V*((refinedTau^refinedB*refinedRho^(1-refinedH))*M)^m
  simp only [mul_pow]; ring

theorem refined_late_scale_at {σ : ℝ} (hσ : 0 ≤ σ) (m : ℕ) :
    (σ^m)^refinedH * (refinedRho^m)^(1-refinedH) =
      (σ^refinedH * refinedRho^(1-refinedH))^m := by
  rw [← Real.rpow_pow_comm hσ, ← Real.rpow_pow_comm (by norm_num : 0 ≤ refinedRho), mul_pow]

theorem refined_late_scale (m : ℕ) :
    ((9/16:ℝ)^m)^refinedH * (refinedRho^m)^(1-refinedH) = refinedK2^m :=
  refined_late_scale_at (by norm_num) m

end Favard
