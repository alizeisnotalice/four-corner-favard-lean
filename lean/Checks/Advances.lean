import LeanTheoremAudit
import Favard
open Favard MeasureTheory Set Filter
namespace Paper

def exteriorCharts : Prop :=
  ∀ k : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ j s : ℕ,
    TriplePatterns.normalizedChart (exteriorFourierLevel k) j s ≤ B

def secondRegion : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
    c*Real.log n ≤ (n:ℝ)*(∫ t in (1/2:ℝ)..(457/623), projLength n 1 t) ∧
    (n:ℝ)*(∫ t in (1/2:ℝ)..(457/623), projLength n 1 t) ≤ C*Real.log n

def remainingInputs : Prop :=
  (∀ a : ℝ, 1/2 < a → a < 1 → exteriorRateBound a 1) →
    terminalShellLaplaceLaw → OrderStatement ∧ LimitStatement
end Paper

#audit_theorem Favard.exteriorFourierChartBound_actual against Paper.exteriorCharts
#audit_theorem Favard.secondRegion_two_sided against Paper.secondRegion
#audit_theorem Favard.full_results_of_rates_and_laplace against Paper.remainingInputs
