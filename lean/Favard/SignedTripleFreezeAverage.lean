import Favard.SignedTripleFreeze
import Favard.SignedSpectrumSplit
import Mathlib.Algebra.BigOperators.Expect

/-! Summing the one-tail freezing error in the true finite pattern law.
The active mass can be supplied by the companion spreading theorem. -/
noncomputable section
open Set MeasureTheory Finset
open scoped Classical BigOperators
namespace Favard.TripleGeometry

private theorem average_abs_le {ι : Type*} [Fintype ι] (f g : ι → ℝ)
    (h : ∀ i, |f i| ≤ g i) : |𝔼 i, f i| ≤ 𝔼 i, g i := by
  simp only [Fintype.expect_eq_sum_div_card,abs_div,
    abs_of_nonneg (show (0:ℝ) ≤ Fintype.card ι by positivity)]
  exact div_le_div_of_nonneg_right
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => h i)) (by positivity)

theorem signedPatternFreeze_bound (j m b : ℕ) {M L B : ℝ}
    (hM : 0 ≤ M) (hL : 0 ≤ L) (hB : 0 ≤ B)
    {w : ℝ → ℝ} {K : Set ℝ} (hw : Continuous w) (hwM : ∀ z, |w z| ≤ M)
    (hwL : ∀ z u, |w z-w u| ≤ L*|z-u|)
    (hK : K ⊆ Iic (1/2:ℝ)) (hwK : ∀ z, w z ≠ 0 → z ∈ K)
    (e₁ e₂ e₃ : Bool)
    (hact : let g := kernelScale (j+1)
      let d := kernelScale m
      (𝔼 p : SignedFrozenPrefix j m,
        (if SignedPrefixActive g d (signedPrefixAxisX p) (signedPrefixAxisY p) K then 1 else 0 : ℝ)) ≤ B*d) :
    let g := kernelScale (j+1)
    let d := kernelScale m
    let q := kernelScale (m+b)
    let F := fun (p : SignedFrozenPrefix j m) (t : SignedTailSample b b (j+1+b)) =>
      (∫ v, signedChartTest g q (digitAxis (signedPatternEquiv j m b (p,t)).1)
        (digitAxis (signedPatternEquiv j m b (p,t)).2) w e₁ e₂ e₃ v ∂signedUnitSquare) -
        (∫ v, signedChartFrozenTest g q d (signedPrefixAxisX p) (signedPrefixAxisY p)
          (signedTailX t) (signedTailY t) w e₁ e₂ e₃ v ∂signedUnitSquare)
    |(𝔼 p, 𝔼 t, F p t)/(16*q)| ≤
      (B*d/(16*q))*(27*(L/2+M/8)*d+2592*M*d*(d/q)) := by
  let g := kernelScale (j+1)
  let d := kernelScale m
  let q := kernelScale (m+b)
  let F := fun (p : SignedFrozenPrefix j m) (t : SignedTailSample b b (j+1+b)) =>
    (∫ v, signedChartTest g q (digitAxis (signedPatternEquiv j m b (p,t)).1)
      (digitAxis (signedPatternEquiv j m b (p,t)).2) w e₁ e₂ e₃ v ∂signedUnitSquare) -
      (∫ v, signedChartFrozenTest g q d (signedPrefixAxisX p) (signedPrefixAxisY p)
        (signedTailX t) (signedTailY t) w e₁ e₂ e₃ v ∂signedUnitSquare)
  let A := fun p : SignedFrozenPrefix j m =>
    SignedPrefixActive g d (signedPrefixAxisX p) (signedPrefixAxisY p) K
  let U := 27*(L/2+M/8)*d+2592*M*d*(d/q)
  have hd : 0 < d := kernelScale_pos m
  have hq : 0 < q := kernelScale_pos (m+b)
  have hq' : q ≤ d := by
    change kernelScale (m+b) ≤ kernelScale m
    rw [signedTailScale]
    apply div_le_self hd.le
    exact one_le_pow₀ (by norm_num)
  have hd' : d ≤ 1 := pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hdis (p : SignedFrozenPrefix j m) (t : SignedTailSample b b (j+1+b)) :
      |F p t| ≤ if A p then U else 0 := by
    obtain ⟨hg,hg'⟩ := scale_bounds j
    obtain ⟨hx,hy⟩ := signedPrefixAxis_admissible p
    obtain ⟨htx,hty⟩ := signedTail_unit t
    obtain ⟨heX,heY⟩ := signedPatternEquiv_axes p t
    have hx' := digitAxis_admissible (signedPatternEquiv j m b (p,t)).1
    have hy' := digitAxis_admissible (signedPatternEquiv j m b (p,t)).2
    rw [heX] at hx'
    rw [heY] at hy'
    dsimp only [F]
    rw [heX,heY]
    by_cases hp : A p
    · rw [if_pos hp]
      exact signedChartFreeze_integral hg hg' hq hq' hM hL hx hy htx hty hx' hy' hw hwM hwL e₁ e₂ e₃
    · rw [if_neg hp]
      obtain ⟨hzero,hzero'⟩ := signedChartFreeze_off hg hg' hq hq' hd' hx hy htx hty hx' hy' hK hwK hp e₁ e₂ e₃
      rw [hzero,hzero',sub_self,abs_zero]
  have hP (p : SignedFrozenPrefix j m) : |𝔼 t, F p t| ≤ if A p then U else 0 :=
    (average_abs_le (F p) _ (hdis p)).trans_eq (Fintype.expect_const _)
  have htotal : |𝔼 p, 𝔼 t, F p t| ≤ U*(B*d) := by
    refine (average_abs_le _ _ hP).trans ?_
    calc
      _ = U*(𝔼 p, (if A p then 1 else 0 : ℝ)) := by
        rw [Finset.mul_expect]
        apply Finset.expect_congr rfl
        intro p _
        by_cases ha : A p <;> simp [ha]
      _ ≤ _ := mul_le_mul_of_nonneg_left hact hU
  change |(𝔼 p, 𝔼 t, F p t)/(16*q)| ≤ (B*d/(16*q))*U
  rw [abs_div,abs_of_pos (show 0 < 16*q by positivity)]
  exact (div_le_div_of_nonneg_right htotal (by positivity)).trans_eq (by ring)

end Favard.TripleGeometry
