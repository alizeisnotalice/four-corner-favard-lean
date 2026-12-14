import LeanTheoremAudit
import Favard.Reduction

open MeasureTheory Set Filter Topology
namespace Paper
open Favard

def folded : Prop :=
  ∀ n : ℕ, favardLength n = 4 / Real.pi *
    (∑ l ∈ Finset.range n, (1/8:ℝ)^l *
      (band (n-l) (directWeight l) + band (n-l-1) (reflectedWeight l))) +
    4 / Real.pi * ∫ t in (0:ℝ)..(1/4:ℝ)^n, slopeLength n t * weight t

def constantFormula : Prop :=
  coefficient = 18 / Real.pi *
    ∑' l : ℕ, (1/8:ℝ)^l / (1 + (1/16:ℝ)^l / 4)^((3:ℝ)/2)

def reduction : Prop :=
  shellUpper → exteriorVanishing → shellInterior →
  (∃ c C : ℝ, 0 < c ∧ c < C ∧ ∀ n : ℕ, 2 ≤ n →
    c * Real.log n / n ≤ favardLength n ∧ favardLength n ≤ C * Real.log n / n) ∧
  Tendsto (fun n : ℕ => (n:ℝ) * favardLength n / Real.log n) atTop
    (𝓝 (18 / Real.pi * ∑' l : ℕ, (1/8:ℝ)^l * weight ((1/4:ℝ)^l / 2)))
end Paper

#audit_theorem Favard.finite_folding against Paper.folded
#audit_theorem Favard.coefficient_eq_paper_series against Paper.constantFormula
#audit_theorem Favard.results_of_shells against Paper.reduction
#print axioms Favard.results_of_shells
