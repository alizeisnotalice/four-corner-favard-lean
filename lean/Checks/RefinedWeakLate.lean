import LeanTheoremAudit
import Favard
open Favard Set MeasureTheory
namespace Paper

def lateContraction : Prop :=
  let τ : ℝ := 4*(847/2500)^2
  let ρ : ℝ := 1191/1000
  0 < (τ^(2/3:ℝ))^(3/11:ℝ)*ρ^(8/11:ℝ) ∧ (τ^(2/3:ℝ))^(3/11:ℝ)*ρ^(8/11:ℝ) < 1

def weakLateStopping : Prop :=
  ∀ {a b U S : ℝ}, 1/2 < a → a < b → b ≤ 1 → 1 ≤ U → 0 ≤ S →
    ∀ {d : ℕ → ℝ → ℝ}, (∀ j, ContinuousOn (d j) (Icc a b)) →
    (∀ t ∈ Icc a b, ∀ j, energyIncrement j t ≤ U*d j t ∧ d j t ≤ U*energyIncrement j t) →
    refinedSpatialInverseInput a b →
    (∀ k : ℕ, 1 ≤ k → ∀ i ≤ (k+2)/2,
      refinedLocalEarlyTest (volume.restrict (Ioc a b)) d i k ((k+2)/2) S) →
    (∀ k : ℕ, 1 ≤ k → refinedTest (volume.restrict (Ioc a b))
      (fun t => smoothX d k ((k+2)/2) t^2 / (((4*(847/2500)^2:ℝ)^(2/3:ℝ))^((k+2)/2))) S) →
    exteriorRateBound a b

def actualLateSquare : Prop :=
  ∀ {a b : ℝ}, 1/2 < a → a < b → b < 1 →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, 1 ≤ k →
      refinedTest (volume.restrict (Ioc a b))
        (fun t => smoothX (refinedSmoothRate refinedChosenTest) k ((k+2)/2) t^2 /
          (((4*(847/2500)^2:ℝ)^(2/3:ℝ))^((k+2)/2))) C
end Paper

#audit_theorem Favard.refined_weak_late_multiplier_mem against Paper.lateContraction
#audit_theorem Favard.exterior_rate_of_refined_local_tests_weak_late against Paper.weakLateStopping
#audit_theorem Favard.refinedChosen_late_square against Paper.actualLateSquare
