import Favard.ExteriorFamilies
import Favard.TripleFreezeExterior
import Favard.SignedThirdMoment
import Favard.NearShellRealWindow

/-! The exact full-angle limit reduced to the exterior rate majorants.
The shrinking-shell Laplace law and exterior cubic input are proved. -/
open Filter Topology Set MeasureTheory
namespace Favard

theorem exterior_vanishing_of_rate_majorants
    (hr : ∀ a : ℝ, 1/2 < a → a < 1 → exteriorRateBound a 1) :
    exteriorVanishing :=
  exteriorVanishing_of_rate_fourierCharts hr exteriorFourierChartBound_actual

theorem full_results_of_rates_and_laplace
    (hr : ∀ a : ℝ, 1/2 < a → a < 1 → exteriorRateBound a 1)
    (hl : terminalShellLaplaceLaw) : OrderStatement ∧ LimitStatement :=
  results_of_exterior_and_recovery (exterior_vanishing_of_rate_majorants hr)
    (normalizedShellRecovery_of_shellLaplaceLaw (shellLaplaceLaw_of_terminalShellLaplaceLaw hl))

theorem terminalShellLaplaceLaw_actual : terminalShellLaplaceLaw :=
  terminalShellLaplaceLaw_of_shellStepThirdMoment shellStepThirdMoment_actual

theorem normalizedShellRecovery_actual : normalizedShellRecovery :=
  normalizedShellRecovery_of_shellStepThirdMoment shellStepThirdMoment_actual

theorem mainShellLimit_actual : mainShellLimit :=
  mainShellLimit_of_shellStepThirdMoment shellStepThirdMoment_actual

theorem terminalShellLaplaceLaw_real_actual :
    ∀ A : ℝ, 0 < A → ∀ ε : ℝ, 0 < ε → ∀ γ : ℝ, 0 < γ → γ < 1/2 →
      ∀ᶠ n : ℕ in atTop, ∀ a : ℝ, (n:ℝ)^(-1+γ) ≤ a → a ≤ (n:ℝ)^(-γ) →
        (∫ t in (1/2+a)..(1/2+2*a), |normalizedShellLaplace n A t-A/(1+A)|) ≤ ε*a :=
  terminalShellLaplaceLaw_real_window terminalShellLaplaceLaw_actual

theorem normalizedShellRecovery_real_actual :
    ∀ ε : ℝ, 0 < ε → ∀ γ : ℝ, 0 < γ → γ < 1/2 →
      ∀ᶠ n : ℕ in atTop, ∀ a : ℝ, (n:ℝ)^(-1+γ) ≤ a → a ≤ (n:ℝ)^(-γ) →
        (∫ t in (1/2+a)..(1/2+2*a), |(n:ℝ)*tilt t*hit t n-1|) ≤ ε*a :=
  normalizedShellRecovery_real_window normalizedShellRecovery_actual

theorem mainShellLimit_real_actual :
    ∀ ε : ℝ, 0 < ε → ∀ γ : ℝ, 0 < γ → γ < 1/2 →
      ∀ᶠ n : ℕ in atTop, ∀ a : ℝ, (n:ℝ)^(-1+γ) ≤ a → a ≤ (n:ℝ)^(-γ) →
        |(n:ℝ)*(∫ t in (1/2+a)..(1/2+2*a), slopeLength n t)-9/4*Real.log 2| ≤ ε :=
  mainShellLimit_real_window_of_normalizedShellRecovery normalizedShellRecovery_actual

theorem shellStepThirdMoment_through_terminal_actual :
    ∀ γ : ℝ, 0 < γ → γ < 1/2 →
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ a : ℝ,
        (n:ℝ)^(-1+γ) ≤ a → a ≤ (n:ℝ)^(-γ) → ∀ i ≤ n,
          ((∫ t in (1/2+a)..(1/2+2*a), ∫ x in Icc (0:ℝ) 1,
            |Z (i+1) t x-Z i t x|^3)/a) ≤ C*(a+(i:ℝ)*a^3) :=
  shellStepThirdMoment_through_terminal shellStepThirdMoment_actual

theorem full_results_of_rates
    (hr : ∀ a : ℝ, 1/2 < a → a < 1 → exteriorRateBound a 1) :
    OrderStatement ∧ LimitStatement :=
  full_results_of_rates_and_laplace hr terminalShellLaplaceLaw_actual

end Favard
