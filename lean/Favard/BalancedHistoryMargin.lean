import Favard.BalancedHistoryCutoff

/-! Uniform starting thresholds for strict short and long exponent margins. -/
noncomputable section
namespace Favard

theorem balanced_exponent_margin_eventual {A B gap : ℝ} (hA : 0 < A) (hgap : 0 < gap) :
    ∃ W : ℝ, 1 ≤ W ∧ ∀ w ≥ W, B ≤ A*Real.exp (gap*w) := by
  by_cases hB : 0 < B
  · let W := max 1 (Real.log (B/A)/gap)
    refine ⟨W,le_max_left _ _,?_⟩
    intro w hw
    have hw' := (div_le_iff₀ hgap).mp ((le_max_right _ _).trans hw)
    have hBA := (Real.log_le_iff_le_exp (div_pos hB hA)).mp
      (show Real.log (B/A) ≤ gap*w by linarith only [hw'])
    have h := (div_le_iff₀ hA).mp hBA
    simpa only [mul_comm] using h
  · exact ⟨1,le_rfl,fun w _ => (le_of_not_gt hB).trans (mul_nonneg hA.le (Real.exp_pos _).le)⟩

/-- At every sufficiently large threshold, a strict short margin absorbs
the same error for all prefix lengths and all finite runs. -/
theorem balancedShortCut_uniform {d C S s A : ℝ} (hd : 0 < d) (hC : 0 ≤ C) (hA : 0 < A)
    (hgap : s < S) :
    ∃ W : ℝ, 1 ≤ W ∧ ∀ w ≥ W, ∀ (F : ℕ → ℝ) (K b : ℕ),
      ((1/2+S)*w ≤ d*K) →
      (∀ k ≤ min K b, A*Real.exp (-s*w) ≤ F k) →
      (∀ k, K ≤ k → k < b → |F (k+1)-F k| ≤ C*Real.exp (w/2-d*k)) →
      Real.exp (-S*w) ≤ F b := by
  obtain ⟨W,hW,h⟩ := balanced_exponent_margin_eventual (B:=1+C/(1-Real.exp (-d))) hA (sub_pos.mpr hgap)
  refine ⟨W,hW,?_⟩
  intro w hw F K b hK hstart hinc
  by_cases hb : K ≤ b
  · exact balancedShortCut_propagate hd hC hb hK (hstart K (le_min le_rfl hb)) (h w hw) hinc
  · apply (show Real.exp (-S*w) ≤ A*Real.exp (-s*w) from ?_).trans
      (hstart b (le_min (le_of_not_ge hb) le_rfl))
    have hnon : 0 ≤ C/(1-Real.exp (-d)) :=
      div_nonneg hC (sub_nonneg.mpr (Real.exp_lt_one_iff.mpr (by linarith)).le)
    have h' := mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right hnon).trans (h w hw))
      (Real.exp_pos (-S*w)).le
    rw [one_mul,mul_assoc,← Real.exp_add,show (S-s)*w+-S*w = -s*w by ring] at h'
    exact h'

/-- The relative-error total for the long-run tail tends to zero at an
arbitrarily small fixed excess in the scaled cutoff. -/
theorem balancedLongCut_uniform {d eps C : ℝ} (hd : 0 < d) (heps : 0 < eps) (hC : 0 ≤ C) :
    ∃ W : ℝ, 1 ≤ W ∧ ∀ w ≥ W,
      C*Real.exp (d/2-d*eps*w/2)/(1-Real.exp (-d/2)) ≤ 1/4 := by
  let B := C*Real.exp (d/2)/(1-Real.exp (-d/2))
  have hden : 0 < 1-Real.exp (-d/2) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  obtain ⟨W,hW,h⟩ := balanced_exponent_margin_eventual (B:=4*B) (A:=1) zero_lt_one
    (show 0 < d*eps/2 by positivity)
  refine ⟨W,hW,fun w hw => ?_⟩
  have hbound : 4*B ≤ Real.exp ((d*eps/2)*w) := by simpa using h w hw
  rw [show d/2-d*eps*w/2=d/2-((d*eps/2)*w) by ring,Real.exp_sub]
  have hExpr : C*(Real.exp (d/2)/Real.exp ((d*eps/2)*w))/(1-Real.exp (-d/2)) =
      B/Real.exp ((d*eps/2)*w) := by dsimp [B]; ring
  rw [hExpr,div_le_iff₀ (Real.exp_pos _)]
  linarith only [hbound]

end Favard
