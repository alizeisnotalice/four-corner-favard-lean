import Favard.BalancedHistoryRecurrences
import Favard.BalancedHistoryMargin

/-! One nonzero short stage of the lower history induction. -/
noncomputable section
namespace Favard.BalancedSchedule

theorem historyR_short_stage {i h k : ℤ} {alpha d C A cap previous S : ℝ}
    (ha : 0 < alpha) (hk : (i:ℝ)+alpha*h=(1+alpha)*k)
    (hd : 0 < d) (hC : 0 ≤ C) (hA : 0 < A) (hS : 0 ≤ S)
    (hc : 0 ≤ tiltPsi i+alpha*tiltPsi h-(1+alpha)*tiltPsi k)
    (hstrict : recurrenceCost alpha previous cap
      (tiltPsi i+alpha*tiltPsi h-(1+alpha)*tiltPsi k) ((1/2+S)/d) < S) :
    ∃ W : ℝ, 1 ≤ W ∧ ∀ w ≥ W, ∀ {P : List ℤ} {b : ℕ} {t : ℝ},
      1/2 < t → t ≤ 1 →
      (∀ l ≤ b, Real.exp (-previous*w) ≤ historyR P k l t) →
      (∀ l ≤ b, historyR P h l t ≤ A*Real.exp (cap*w)) →
      (∀ l < b, |historyR P i (l+1) t-historyR P i l t| ≤ C*Real.exp (w/2-d*l)) →
      Real.exp (-S*w) ≤ historyR P i b t := by
  let cost := tiltPsi i+alpha*tiltPsi h-(1+alpha)*tiltPsi k
  let cut := (1/2+S)/d
  let factor := Real.exp (-cost)/(A^alpha)
  have hcut : 0 ≤ cut := div_nonneg (by linarith) hd.le
  have hf : 0 < factor := div_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hA _)
  obtain ⟨W,hW,hstage⟩ := balancedShortCut_uniform hd hC hf hstrict
  refine ⟨W,hW,?_⟩
  intro w hw P b t ht hu hprev hopp hinc
  let K := ⌈cut*w⌉₊
  have hw₀ : 0 ≤ w := by linarith
  have hK : (1/2+S)*w ≤ d*(K:ℝ) := by
    calc
      _ = cut*w*d := by dsimp [cut]; field_simp
      _ ≤ (K:ℝ)*d := mul_le_mul_of_nonneg_right (Nat.le_ceil _) hd.le
      _ = _ := by ring
  have hK' : (K:ℝ) ≤ cut*w+1 := (Nat.ceil_lt_add_one (mul_nonneg hcut hw₀)).le
  exact hstage w hw (fun l => historyR P i l t) K b hK
    (fun l hl => by
      obtain ⟨hlK,hlb⟩ := le_min_iff.mp hl
      exact historyR_lower_before_cut ha hk ht hu hA
        ((Nat.cast_le.mpr hlK).trans hK') (hprev l hlb) (hopp l hlb) hc)
    (fun l _ hl => hinc l hl)

end Favard.BalancedSchedule
