import Favard.LaggedCoarsePositiveMoment
import Favard.LaggedCoarsePositiveRow72Order6
import Favard.LaggedOpposingWeights

/-! The first checked spatial positive moment in the archived J1 schedule. -/
noncomputable section
open Set MeasureTheory
namespace Favard.LaggedCoarsePositive
set_option maxHeartbeats 0
set_option maxRecDepth 32768

theorem env72_prob : ProbabilityBounds env72.p (fun d : Digit => laggedTiltProb (-72) d.1 d.2) := by
  rintro ⟨i,j⟩
  refine ⟨(laggedTiltProb_pos _ _ _).le, (LaggedSpatial.opposingBound_three i j).trans ?_⟩
  fin_cases i <;> fin_cases j <;> norm_num [env72, ProbBounds.at, LaggedSpatial.opposingBound, unit]

theorem moment72Order6 :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ Icc (13821/18432:ℝ) (13827/18432), ∀ b : ℕ,
      let f := ((laggedTiltedTransfer (-72) u)^[b]) TiltedPositive.one
      Integrable (fun x => (f x)^6) ∧
        (∫ x, (f x)^6) ≤ C * (1176199/1000000:ℝ)^b :=
  moment_of_checks (r := row72Order6) (-72) row72Order6_checked env72_prob env72_ord_positive

end Favard.LaggedCoarsePositive
