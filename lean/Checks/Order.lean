import LeanTheoremAudit
import Favard

open MeasureTheory Set Filter Topology
namespace Paper
open Favard

def order : Prop :=
  ∃ c C : ℝ, 0 < c ∧ c < C ∧ ∀ n : ℕ, 2 ≤ n →
    c * Real.log n / n ≤ favardLength n ∧ favardLength n ≤ C * Real.log n / n

def expectedOrder : Prop := nearStopping → exteriorStopping → order

def expectedLimit : Prop := nearShellBound → exteriorVanishing → mainShellLimit →
  order ∧ Tendsto (fun n : ℕ => (n:ℝ) * favardLength n / Real.log n) atTop
    (𝓝 (18 / Real.pi * ∑' l : ℕ, (1/8:ℝ)^l * weight ((1/4:ℝ)^l / 2)))

def expectedTransfer : Prop :=
  ∀ (n : ℕ) (t : ℝ), 1/2 ≤ t → t ≤ 1 →
    (energy (n+1) t - energy n t)/2 =
    (1/4:ℝ)^(n+1) * ((transfer (3*t/(1+t)))^[n] tent)
      (3 - 3*t/(1+t) - 3*t/(1+t))

end Paper

#audit_theorem Favard.order_of_stopping against Paper.expectedOrder
#audit_theorem Favard.results_of_three_estimates against Paper.expectedLimit
#audit_theorem Favard.energyIncrement_eq_transfer against Paper.expectedTransfer
