import Favard.ExteriorRatio
import Favard.SharpShell

/-! Combining the integrated stopping argument on shrinking shells with the
geometric recovery estimate. The remaining hypotheses retain their slope measures. -/

noncomputable section
open MeasureTheory Set Filter
namespace Favard

/-- A dimensionless square moment on near shells, together with the stopping
bound when the common localization error is at most one. -/
def nearRateControl : Prop :=
  ∃ b C : ℝ, 0 < b ∧ 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∀ a : ℝ, 0 < a → a ≤ 1/4 → a ≤ b →
    ∃ D M e : ℝ → ℝ,
    IntervalIntegrable (fun t => M t^2) volume (1/2+a) (1/2+2*a) ∧
    IntervalIntegrable e volume (1/2+a) (1/2+2*a) ∧
    (∫ t in (1/2+a)..(1/2+2*a), M t^2) ≤ C*a ∧
    (n:ℝ)*(∫ t in (1/2+a)..(1/2+2*a), e t) ≤ C ∧
    ∀ᵐ t ∂volume.restrict (Ioc (1/2+a) (1/2+2*a)),
      0 ≤ e t ∧ 0 < D t ∧ 1 ≤ M t ∧ tilt t / D t ≤ M t ∧
      (∀ i < delayDepth n + 1, energyIncrement i t / tilt t ≤ M t) ∧
      (e t ≤ 1 → stopBudget n t (1 + energy (delayDepth n + 1) t / D t))

theorem nearShellBound_of_rate_control (h : nearRateControl) : nearShellBound := by
  obtain ⟨b,C,hb,hC,h⟩ := h
  let K := 1920/Real.log 4 + 2/Real.log 2
  have hK : 0 < K := by dsimp [K]; positivity
  let A := 114688*(1+2*C)+2*C+114688*2*K*C
  refine ⟨b,A,hb,by dsimp [A]; positivity,?_⟩
  intro n hn a ha ha' hab
  obtain ⟨D,M,e,hi,hei,hm,he,hg⟩ := h n hn a ha ha' hab
  have hs := near_from_square_envelope (by omega : 0 < n) ha ha' hi hei hm hg
  have hD : ((delayDepth n + 1 : ℕ) : ℝ) ≤ K*Real.log n := by
    simpa only [Nat.cast_add, Nat.cast_one] using delayDepth_bound hn
  have hlog := Real.log_nonneg (show 1 ≤ (n:ℝ) by exact_mod_cast (by omega : 1 ≤ n))
  have hcost := mul_le_mul_of_nonneg_right hD (mul_nonneg hC.le ha.le)
  have hA : 114688*2*K*C ≤ A := by dsimp [A]; linarith
  have hB := mul_le_mul_of_nonneg_right hA (mul_nonneg ha.le hlog)
  dsimp [A] at *
  linarith only [hs,he,hcost,hB,ha',mul_pos hK hC]

theorem results_of_rate_and_recovery (h : nearRateControl) (he : exteriorVanishing)
    (hi : normalizedShellRecovery) : OrderStatement ∧ LimitStatement :=
  results_of_three_estimates (nearShellBound_of_rate_control h) he
    (mainShellLimit_of_normalizedShellRecovery hi)

end Favard
