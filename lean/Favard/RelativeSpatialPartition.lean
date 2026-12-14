import Favard.FrozenSpace

/-! Equal angular bins with both width bounds and exact integral summation. -/
noncomputable section
open MeasureTheory Set
namespace Favard

theorem relative_equal_bins {c d δ A : ℝ} (hcd : c < d) (hδ : 0 < δ)
    (hδ₁ : δ ≤ 1) (hA : 0 < A) :
    ∃ (n : ℕ) (L : ℝ) (x : ℕ → ℝ), 0 < L ∧ L ≤ δ/A ∧ δ/L ≤ A+1/(d-c) ∧
      x 0 = c ∧ x n = d ∧ StrictMono x ∧ ∀ j, x (j+1)-x j=L := by
  let ℓ := d-c
  let n := ⌈A*ℓ/δ⌉₊
  let L := ℓ/(n:ℝ)
  let x (j : ℕ) := c+(j:ℝ)*L
  have hℓ : 0 < ℓ := sub_pos.mpr hcd
  have hratio : 0 < A*ℓ/δ := by positivity
  have hn : 0 < n := Nat.one_le_ceil_iff.mpr hratio
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hL : 0 < L := div_pos hℓ hn'
  have hlow : A*ℓ/δ ≤ n := Nat.le_ceil _
  have hu : (n:ℝ) ≤ A*ℓ/δ+1 := (Nat.ceil_lt_add_one hratio.le).le
  have hprod : L*(n:ℝ)=ℓ := div_mul_cancel₀ _ hn'.ne'
  refine ⟨n,L,x,hL,?_,?_,by simp [x],?_,?_,?_⟩
  · dsimp [L]
    rw [div_le_div_iff₀ hn' hA]
    linarith only [(div_le_iff₀ hδ).mp hlow]
  · change δ/(ℓ/(n:ℝ)) ≤ A+1/ℓ
    rw [div_div_eq_mul_div,div_le_iff₀ hℓ]
    have hu' := mul_le_mul_of_nonneg_right hu hδ.le
    field_simp [hδ.ne',hℓ.ne'] at hu' ⊢
    nlinarith [mul_le_mul_of_nonneg_right hδ₁ hℓ.le]
  · change c+(n:ℝ)*L=d
    dsimp [ℓ] at hprod
    linarith only [hprod]
  · intro i j hij
    change c+(i:ℝ)*L < c+(j:ℝ)*L
    linarith only [mul_lt_mul_of_pos_right (show (i:ℝ) < (j:ℝ) by exact_mod_cast hij) hL]
  · intro j
    dsimp [x]; push_cast; ring

theorem relative_sum_bins {c d : ℝ} {n : ℕ} {x : ℕ → ℝ}
    (h₀ : x 0=c) (hn : x n=d) (hx : Monotone x) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Icc c d)) :
    (∑ j ∈ Finset.range n, ∫ z in Icc (x j) (x (j+1)), f z) = ∫ z in Icc c d, f z := by
  have hsub (j : ℕ) (hj : j<n) : Icc (x j) (x (j+1)) ⊆ Icc c d :=
    Icc_subset_Icc (h₀ ▸ hx (Nat.zero_le j)) (hn ▸ hx (Nat.succ_le_of_lt hj))
  have hi (j : ℕ) (hj : j<n) : IntervalIntegrable f volume (x j) (x (j+1)) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (hx (Nat.le_succ j))).mpr (hf.mono_set (hsub _ hj))
  have he (a b : ℝ) (hab : a ≤ b) : (∫ z in Icc a b, f z) = ∫ z in a..b, f z := by
    rw [intervalIntegral.integral_of_le hab,integral_Icc_eq_integral_Ioc]
  simp_rw [he _ _ (hx (Nat.le_succ _))]
  rw [← h₀,← hn, he _ _ (hx (Nat.zero_le _))]
  exact intervalIntegral.sum_integral_adjacent_intervals hi

end Favard
