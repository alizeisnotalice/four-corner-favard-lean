import Favard.FirstRegion
import Favard.DelayedMomentIntegral
import Favard.ExteriorChartsFourier
import Favard.LaplaceRecoveryWindow

/-! The paper's compact exterior inputs combined using the certified row cover. -/
noncomputable section
open MeasureTheory Set
namespace Favard

/-- Spatial inverse second moments of the original profiles on a dual row. -/
def DualRowMoment (b : Cover.Band) : Prop :=
  ∀ {i p R a d : ℕ}, Cover.Row.dual i p R a d ∈ b.rows →
    ∀ r ∈ Ioo (0:ℝ) 1, ∃ H ≥ 0, ∀ z ∈ Icc (1/3:ℝ) (1/2),
      (Cover.Row.dual i p R a d).On (3*z) → ∀ n : ℕ,
      (∫ x in Icc (-1+r) (1-r), (relativeProfile n z x)⁻¹^2) ≤ H*(2309/2000:ℝ)^n

/-- Polynomial history bound for a compact restriction of a refined or flat row. -/
def RowHistory (r : Cover.Row) : Prop :=
  ∀ a d : ℝ, 1/2 < a → a ≤ d → d ≤ 1 →
    (∀ t ∈ Icc a d, r.On (normShift t)) → delayedHistoryMomentInput a d

theorem exterior_rate_of_history {a b : ℝ} (ha : 1/2 < a) (hab : a ≤ b) (hb : b ≤ 1)
    (h : delayedHistoryMomentInput a b) : exteriorRateBound a b := by
  obtain ⟨H,hH,hX⟩ := exterior_difference_moment ha hab hb
  exact exteriorRateBound_of_summable ha hab hb
    (summable_recipCost_of_delayed_history ha hab hb hH.le hX h)

private theorem dualRow_patch {c : ℝ} (hc : 1/2 < c) (b : Cover.Band)
    {i p R a d : ℕ} (hr : Cover.Row.dual i p R a d ∈ b.rows)
    (hdual : DualRowMoment b) : patchRateBound (rowSlopeSet c b (Cover.Row.dual i p R a d)) := by
  apply patchRateBound_of_row_intervals hc
  intro α β hα hαβ hβ hrow
  apply exterior_rate_of_spatial_inverse hα hαβ hβ
  intro r hr'
  obtain ⟨H,hH,h⟩ := hdual hr r hr'
  refine ⟨H,hH,?_⟩
  intro z hz n
  have h₀ : (1/3:ℝ) ≤ α/(1+α) := (le_div_iff₀ (by linarith)).mpr (by linarith)
  have h₁ : β/(1+β) ≤ (1/2:ℝ) := (div_le_iff₀ (by linarith)).mpr (by linarith)
  have hz' : z ∈ Icc (1/3:ℝ) (1/2) := ⟨h₀.trans hz.1,hz.2.trans h₁⟩
  have hp : 0 < 1-z := by linarith [hz'.2]
  have ht : z/(1-z) ∈ Icc α β := by
    constructor
    · have h₁ := (div_le_iff₀ (by linarith : 0 < 1+α)).mp hz.1
      exact (le_div_iff₀ hp).mpr (by linarith only [h₁])
    · have h₂ := (le_div_iff₀ (by linarith : 0 < 1+β)).mp hz.2
      exact (div_le_iff₀ hp).mpr (by linarith only [h₂])
  have hzEq : normShift (z/(1-z)) = 3*z := by
    unfold normShift
    field_simp [hp.ne']
    <;> ring
  exact h z hz' (hzEq ▸ hrow _ ht) n

/-- The two certificate routes near the left endpoint, the three intermediate
gaps, and the flat endpoint yield the global exterior rate majorant. -/
theorem exterior_rate_of_certificate_families
    (hcontinuous : continuousRowGrowth) (hdual : ∀ b, DualRowMoment b)
    (hrefined : ∀ (b : Cover.Band) (i g p R j y : ℕ), Cover.Row.refined i g p R j y ∈ b.rows →
      ∀ a d : ℝ, 1/2 < a → a ≤ d → d ≤ 1 →
      (∀ t ∈ Icc a d, (Cover.Row.refined i g p R j y).On (normShift t)) → exteriorRateBound a d)
    (hflat : ∀ (b : Cover.Band) (i R j k e : ℕ), Cover.Row.flat i R j k e ∈ b.rows →
      RowHistory (Cover.Row.flat i R j k e))
    {c : ℝ} (hc : 1/2 < c) : exteriorRateBound c 1 := by
  apply exteriorRateBound_of_rows hc
  intro b r hr
  cases r with
  | continuous i n a d =>
    apply patchRateBound_of_row_intervals hc
    intro α β hα hαβ hβ hsub
    exact exterior_rate_of_growth hα hαβ hβ (by norm_num : (0:ℝ)<1/50)
      (fun m l t ht => hcontinuous b hr t (hα.le.trans ht.1) (ht.2.trans hβ) (hsub t ht) m l)
  | dual i p R a d =>
    exact dualRow_patch hc b hr (hdual b)
  | refined i g p R j y =>
    exact patchRateBound_of_row_intervals hc b _ (hrefined b i g p R j y hr)
  | flat i R j k e =>
    apply patchRateBound_of_row_intervals hc
    intro α β hα hαβ hβ hsub
    exact exterior_rate_of_history hα hαβ hβ (hflat b i R j k e hr α β hα hαβ hβ hsub)

theorem limit_of_exterior_rate_fourier_terminal
    (hr : ∀ c : ℝ, 1/2 < c → c < 1 → exteriorRateBound c 1)
    (hc : exteriorFourierChartBound) (hl : terminalShellLaplaceLaw) : LimitStatement :=
  (results_of_exterior_and_recovery (exteriorVanishing_of_rate_fourierCharts hr hc)
    (normalizedShellRecovery_of_shellLaplaceLaw (shellLaplaceLaw_of_terminalShellLaplaceLaw hl))).2

end Favard
