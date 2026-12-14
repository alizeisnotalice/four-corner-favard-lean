import Favard.LaggedHistory

/-! The schedule's lower runs in delayed coordinates become upper restart
ratios after the one-step reindexing and comparison of the rates. -/

noncomputable section
open Set MeasureTheory
namespace Favard

/-- The delayed history expressed at the depth of the original chain. -/
def laggedHistoryShift (F : ℕ → ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => exteriorT 0
  | n+1 => F n

/-- The missing analytic run bound on the actual delayed history and rate.
The prefix and restart indices in this input are delayed depths. -/
def laggedHistoryLowerRunInput (a b L C W : ℝ) (d : ℕ) (F D : ℕ → ℝ → ℝ) : Prop :=
  ∀ (n : ℕ) (w : ℝ), W ≤ w → ∃ bad : Fin 6 → Set ℝ,
    (∀ i, (volume.restrict (Ioc a b)).real (bad i) ≤ C*((n:ℝ)+1)^d*Real.exp (-w)) ∧
    ∀ (i : Fin 6) (t : ℝ), t ∈ Ioc a b → t ∉ bad i →
      (laggedHistoryLeft i = 0 ∨ laggedHistoryThreshold w (laggedHistoryLeft i) <
        F (min n ⌈laggedHistoryBeta*w⌉₊) t) →
      F (min n ⌈laggedHistoryBeta*w⌉₊) t ≤ laggedHistoryThreshold w (laggedHistoryRight i) →
      ∀ k ∈ Finset.Icc (min n ⌈laggedHistoryBeta*w⌉₊) n,
        Real.exp (-((laggedHistoryLong i:ℝ)/1000000000*w))/L ≤ D n t / D k t

theorem laggedHistory_restart_of_lower_runs {a b L C W : ℝ} {d : ℕ} {F D : ℕ → ℝ → ℝ}
    (ha : 1/2 < a) (hb : b ≤ 1) (hL : 1 ≤ L) (hC : 0 ≤ C) (hW : 0 ≤ W)
    (hrate : ∀ n t, t ∈ Ioc a b → (1/8)*D n t ≤ energyIncrement (n+1) t ∧
      energyIncrement (n+1) t ≤ 16*D n t)
    (h : laggedHistoryLowerRunInput a b L C W d F D) :
    laggedHistoryRestartInput a b (128*L) C W d (laggedHistoryShift F) := by
  intro n w hw
  cases n with
  | zero =>
    refine ⟨fun _ => ∅, fun _ => by simp; positivity, ?_⟩
    intro i t ht _ _ _ k hk
    have hk₀ : k = 0 := Nat.eq_zero_of_le_zero (Finset.mem_Icc.mp hk).2
    have ht₀ := energyIncrement_pos 0 (ha.trans ht.1) (ht.2.trans hb)
    subst k
    rw [exteriorQ, div_self ht₀.ne']
    have hv : 1 ≤ Real.exp ((laggedHistoryLong i:ℝ)/1000000000*w) :=
      Real.one_le_exp (by have := hW.trans hw; positivity)
    exact hv.trans (le_mul_of_one_le_left (Real.exp_pos _).le (by linarith))
  | succ n =>
    obtain ⟨bad,hbad,hrun⟩ := h n w hw
    refine ⟨bad,fun i => (hbad i).trans ?_,?_⟩
    · apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      apply mul_le_mul_of_nonneg_left _ hC
      gcongr
      omega
    intro i t ht hgood hlo hhi k hk
    have hk' := Finset.mem_Icc.mp hk
    rw [laggedHistoryPrefix_succ] at hk'
    have hk₀ : k ≠ 0 := by omega
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk₀
    have hm : m ∈ Finset.Icc (min n ⌈laggedHistoryBeta*w⌉₊) n :=
      Finset.mem_Icc.mpr ⟨by omega,by omega⟩
    rw [laggedHistoryPrefix_succ] at hlo hhi
    have hl := hrun i t ht hgood hlo hhi m hm
    have hp (q : ℕ) : 0 < energyIncrement (q+1) t := energyIncrement_pos _ (ha.trans ht.1) (ht.2.trans hb)
    have hd (q : ℕ) : 0 < D q t := by linarith only [hp q,(hrate q t ht).2]
    have hr : exteriorQ (m+1) (n+1) t ≤ 128*(D m t / D n t) := by
      apply (div_le_iff₀ (hp n)).mpr
      calc
        energyIncrement (m+1) t ≤ 16*D m t := (hrate m t ht).2
        _ = (128*(D m t / D n t))*((1/8)*D n t) := by field_simp [(hd n).ne']; ring
        _ ≤ (128*(D m t / D n t))*energyIncrement (n+1) t :=
          mul_le_mul_of_nonneg_left (hrate n t ht).1
            (mul_nonneg (by norm_num) (div_nonneg (hd m).le (hd n).le))
    have hf := (inv_le_inv₀ (div_pos (hd n) (hd m))
      (div_pos (Real.exp_pos _) (zero_lt_one.trans_le hL))).mpr hl
    rw [inv_div, inv_div] at hf
    have he : L / Real.exp (-((laggedHistoryLong i:ℝ)/1000000000*w)) =
        L*Real.exp ((laggedHistoryLong i:ℝ)/1000000000*w) := by
      rw [div_eq_mul_inv, ← Real.exp_neg, neg_neg]
    rw [he] at hf
    exact hr.trans ((mul_le_mul_of_nonneg_left hf (by norm_num : (0:ℝ) ≤ 128)).trans_eq (by ring))

/-- Conditional first-gap moment directly from the delayed-coordinate inputs.
The fifth moment is taken on the original rates, as in the spatial proof. -/
theorem laggedHistory_moment_of_lower_runs {a b L C W : ℝ} {d : ℕ} {F D : ℕ → ℝ → ℝ}
    (ha : 1/2 < a) (hab : a ≤ b) (hb : b ≤ 1) (hL : 1 ≤ L) (hC : 0 ≤ C) (hW : 0 ≤ W)
    (hcompare : ∀ n t, t ∈ Ioc a b → exteriorT (n+1) t ≤ 128*F n t ∧
      F n t ≤ 128*exteriorT (n+1) t)
    (hrate : ∀ n t, t ∈ Ioc a b → (1/8)*D n t ≤ energyIncrement (n+1) t ∧
      energyIncrement (n+1) t ≤ 16*D n t)
    (hfifth : ∀ j : ℕ, (∫ t in Ioc a b, exteriorT j t^5) ≤ C*((j:ℝ)+1)^d*laggedHistoryRho^j)
    (h : laggedHistoryLowerRunInput a b L C W d F D) : delayedHistoryMomentInput a b := by
  apply laggedHistory_moment_of_restarts ha hab hb (by norm_num : (1:ℝ) ≤ 128)
    (by linarith : (1:ℝ) ≤ 128*L) hC _ hfifth (laggedHistory_restart_of_lower_runs ha hb hL hC hW hrate h)
  intro j t ht
  cases j with
  | zero =>
    change exteriorT 0 t ≤ 128*exteriorT 0 t ∧ exteriorT 0 t ≤ 128*exteriorT 0 t
    have hT : 0 ≤ exteriorT 0 t :=
      div_nonneg (zero_le_one.trans (exteriorHistory_one_le 0 t)) (energyIncrement_nonneg 0 t)
    exact ⟨by linarith only [hT],by linarith only [hT]⟩
  | succ j => exact hcompare j t ht

end Favard
