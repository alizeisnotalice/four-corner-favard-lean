import Favard.Reduction

/-! The stopping estimate is needed only in a fixed neighborhood of the
tiling slope. On the remaining shells a fixed exterior bound suffices. -/
noncomputable section
open Filter Topology
namespace Favard

def fixedExteriorBound : Prop :=
  ∀ c : ℝ, 1/2 < c → c < 1 → ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, 2 ≤ n →
    (n:ℝ) * (∫ t in c..1, slopeLength n t) ≤ B * Real.log n

def nearShellBound : Prop :=
  ∃ b A : ℝ, 0 < b ∧ 0 < A ∧ ∀ n : ℕ, 2 ≤ n → ∀ a : ℝ,
    0 < a → a ≤ 1/4 → a ≤ b →
    (n:ℝ) * (∫ t in (1/2 + a)..(1/2 + 2*a), slopeLength n t) ≤ A * (1 + a * Real.log n)

theorem fixedExteriorBound_of_vanishing (he : exteriorVanishing) : fixedExteriorBound := by
  intro c hc hc'
  let f (n : ℕ) := (n:ℝ) * (∫ t in c..1, slopeLength n t) / Real.log n
  have hL : Tendsto (fun n => f n + 1) atTop (𝓝 1) := by
    simpa only [zero_add] using (he c hc hc').add_const (1:ℝ)
  have hl {n : ℕ} (hn : 2 ≤ n) : 0 < Real.log n :=
    Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hp (n : ℕ) (hn : 2 ≤ n) : 0 < f n + 1 := by
    have hi := intervalIntegral.integral_nonneg_of_forall (f := slopeLength n) hc'.le
      (fun t => (slopeLength_pos n t).le) (μ := MeasureTheory.volume)
    exact add_pos_of_nonneg_of_pos (div_nonneg (mul_nonneg (Nat.cast_nonneg _) hi)
      (hl hn).le) zero_lt_one
  obtain ⟨m,B,hm,hB,hb⟩ := exists_bounds_of_tendsto_pos hL zero_lt_one hp
  exact ⟨B,hm.trans hB, fun n hn => (div_le_iff₀ (hl hn)).mp
    ((le_add_of_nonneg_right zero_le_one).trans (hb n hn).2)⟩

theorem shellUpper_of_near_and_exterior (ha : nearShellBound) (he : fixedExteriorBound) :
    shellUpper := by
  obtain ⟨b,A,hb,hA,hnear⟩ := ha
  let r := min b (1/4)
  have hr : 0 < r := lt_min hb (by norm_num)
  have hu : r ≤ 1/4 := min_le_right _ _
  obtain ⟨B,hB,hout⟩ := he (1/2+r) (by linarith) (by linarith)
  let C := max A (B/r)
  have hC : 0 < C := lt_of_lt_of_le hA (le_max_left _ _)
  refine ⟨C, hC, ?_⟩
  intro n hn k
  have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hpos : 0 < radius k := by unfold radius; positivity
  have hk : radius k ≤ 1/2 := pow_le_of_le_one (by norm_num) (by norm_num) (Nat.succ_ne_zero k)
  have hs : radius (k+1) = radius k * (1/2) := by unfold radius; rw [pow_succ _ (k+1)]
  by_cases h : radius (k+1) ≤ b
  · have hstep := hnear n hn (radius (k+1)) (by linarith) (by linarith) h
    rw [show 2 * radius (k+1) = radius k by linarith] at hstep
    exact hstep.trans (mul_le_mul (le_max_left _ _) (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (by linarith) hlog.le)) (by rw [hs]; positivity) hC.le)
  · have hbr : r ≤ radius (k+1) := (min_le_left b _).trans (not_le.mp h).le
    have hratio : B ≤ C * radius k :=
      ((div_le_iff₀ hr).mp (show B/r ≤ C from le_max_right _ _)).trans
        (mul_le_mul_of_nonneg_left (by linarith) hC.le)
    unfold shell
    calc
      _ ≤ (n:ℝ) * (∫ t in (1/2+r)..1, slopeLength n t) := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        exact intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
          (Eventually.of_forall fun t => (slopeLength_pos n t).le)
          ((continuous_slopeLength n).intervalIntegrable _ _)
      _ ≤ B * Real.log n := hout n hn
      _ ≤ C * (1 + radius k * Real.log n) := by
        linarith [mul_le_mul_of_nonneg_right hratio hlog.le]

/-- The power window in the coefficient manuscript, restricted to the
dyadic values of a that are actually used. -/
def mainShellLimit : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ γ : ℝ, 0 < γ → γ < 1/2 →
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, (n:ℝ)^(-1+γ) ≤ radius (k+1) →
      radius (k+1) ≤ (n:ℝ)^(-γ) → |shell n k - 9/4 * Real.log 2| ≤ ε

theorem results_of_three_estimates (ha : nearShellBound)
    (he : exteriorVanishing) (hi : mainShellLimit) : OrderStatement ∧ LimitStatement :=
  results_of_shells (shellUpper_of_near_and_exterior ha (fixedExteriorBound_of_vanishing he))
    he (shellInterior_of_power hi)

end Favard
