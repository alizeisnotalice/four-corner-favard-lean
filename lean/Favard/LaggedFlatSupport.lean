import Favard.LaggedFlatBounds

/-! Both deterministic flat comparisons hold on the full state line. -/
noncomputable section
open Set
namespace Favard.LaggedSpatial

theorem flatUpper_nonneg (x : ℝ) : 0 ≤ flatUpper x := by
  unfold flatUpper
  split
  · exact flatProfile_nonneg _ _
  · norm_num

theorem flatUpper_le (x : ℝ) : flatUpper x ≤ (2:ℝ)^48 := by
  unfold flatUpper
  split
  · let q := ⌊320*x⌋
    let t := 320*x-q
    have ht : t ∈ Icc 0 1 := ⟨sub_nonneg.mpr (Int.floor_le _), (Int.fract_lt_one _).le⟩
    have hv (k : ℤ) : (flatKnots flatPlusData k:ℝ) ≤ (2:ℝ)^48 := by
      unfold flatKnots
      split
      · exact_mod_cast (Nat.mod_lt _ (by decide : 0 < (2:ℕ)^48)).le
      · norm_num
    unfold flatProfile
    rw [show 320*x = (q:ℝ)+t by dsimp [t]; ring, knotSpline_cell _ q ht]
    nlinarith only [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr (hv q)),
      mul_nonneg ht.1 (sub_nonneg.mpr (hv (q+1)))]
  · positivity

private theorem flatNumerator_nonneg (u x : ℝ) {g : ℝ → ℝ} (hg : ∀ y, 0 ≤ g y) :
    0 ≤ flatNumerator u g x := by
  unfold flatNumerator
  exact Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ =>
    mul_nonneg (by unfold flatWeight; split_ifs <;> norm_num) (hg _)))

theorem flatLower_bound_global {u : ℝ} (hu : u ∈ Icc (2879/3840:ℝ) (2881/3840)) (x : ℝ) :
    Real.exp (-eta) * flatLower x ≤ flatTransfer u flatLower x := by
  by_cases hx : |x| ≤ 1
  · exact flatLower_bound hu hx
  · have hφ : tent x = 0 := max_eq_right (by linarith)
    have hg : flatLower x = 0 := le_antisymm (by simpa [hφ] using (flatLower_support_comparison (x := x)).2)
      (flatLower_support_comparison (x := x)).1
    rw [hg, mul_zero]
    exact div_nonneg (flatNumerator_nonneg _ _ fun y => (flatLower_support_comparison (x := y)).1) (by norm_num)

theorem flatUpper_bound_global {u : ℝ} (hu : u ∈ Icc (2879/3840:ℝ) (2881/3840)) (x : ℝ) :
    flatTransfer u flatUpper x ≤ Real.exp eta * flatUpper x := by
  by_cases hx : |x| ≤ 1
  · exact flatUpper_bound hu hx
  have hu₀ : 0 ≤ u := by linarith [hu.1]
  have hu₁ : 0 ≤ 3-u := by linarith [hu.2]
  have hd (i : Fin 3) : |transferStep i| ≤ 1 := by
    fin_cases i <;> norm_num [transferStep]
  have hs (i j : Fin 3) : |transferStep i*u+transferStep j*(3-u)| ≤ 3 := calc
    _ ≤ |transferStep i*u| + |transferStep j*(3-u)| := abs_add_le ..
    _ ≤ 1*u+1*(3-u) := by
      rw [abs_mul, abs_mul, abs_of_nonneg hu₀, abs_of_nonneg hu₁]
      exact add_le_add (mul_le_mul_of_nonneg_right (hd i) hu₀) (mul_le_mul_of_nonneg_right (hd j) hu₁)
    _ = _ := by ring
  have harg (i j : Fin 3) : ¬ |4*x+transferStep i*u+transferStep j*(3-u)| ≤ 1 := by
    intro hi
    have hd' := abs_le.mp (hs i j)
    have hi' := abs_le.mp hi
    exact hx (abs_le.mpr ⟨by linarith [hd'.2,hi'.1], by linarith [hd'.1,hi'.2]⟩)
  unfold flatTransfer flatNumerator flatUpper
  simp only [hx, ↓reduceIte, harg, mul_zero, Finset.sum_const_zero, zero_div, le_refl]

end Favard.LaggedSpatial
