import Favard.LaggedCoarsePositiveMoment
import Favard.LaggedOpposingWeights
import Favard.LaggedCoarsePositiveRow144Order4
import Favard.LaggedCoarsePositiveRow144Order5
import Favard.LaggedCoarsePositiveRow144Order7
import Favard.LaggedCoarsePositiveRow144Order11
import Favard.LaggedCoarsePositiveRow144Order12

/-! The spatial moment bounds used for this law in the archived J1 schedule. -/
noncomputable section
open Set MeasureTheory
namespace Favard.LaggedCoarsePositive
set_option maxHeartbeats 0
set_option maxRecDepth 32768

theorem env144_prob : ProbabilityBounds env144.p (fun d : Digit => laggedTiltProb (-144) d.1 d.2) := by
  rintro ⟨i,j⟩
  refine ⟨(laggedTiltProb_pos _ _ _).le, (LaggedSpatial.opposingBound_six i j).trans ?_⟩
  fin_cases i <;> fin_cases j <;> norm_num [env144, ProbBounds.at, LaggedSpatial.opposingBound, unit]


theorem moment144Order4 :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ Icc (13821/18432:ℝ) (13827/18432), ∀ b : ℕ,
      let f := ((laggedTiltedTransfer (-144) u)^[b]) TiltedPositive.one
      Integrable (fun x => (f x)^4) ∧
        (∫ x, (f x)^4) ≤ C * (1284594/1000000:ℝ)^b :=
  moment_of_checks (r := row144Order4) (-144) row144Order4_checked env144_prob env144_ord_positive

theorem moment144Order5 :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ Icc (13821/18432:ℝ) (13827/18432), ∀ b : ℕ,
      let f := ((laggedTiltedTransfer (-144) u)^[b]) TiltedPositive.one
      Integrable (fun x => (f x)^5) ∧
        (∫ x, (f x)^5) ≤ C * (1483796/1000000:ℝ)^b :=
  moment_of_checks (r := row144Order5) (-144) row144Order5_checked env144_prob env144_ord_positive

theorem moment144Order7 :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ Icc (13821/18432:ℝ) (13827/18432), ∀ b : ℕ,
      let f := ((laggedTiltedTransfer (-144) u)^[b]) TiltedPositive.one
      Integrable (fun x => (f x)^7) ∧
        (∫ x, (f x)^7) ≤ C * (2078709/1000000:ℝ)^b :=
  moment_of_checks (r := row144Order7) (-144) row144Order7_checked env144_prob env144_ord_positive

theorem moment144Order11 :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ Icc (13821/18432:ℝ) (13827/18432), ∀ b : ℕ,
      let f := ((laggedTiltedTransfer (-144) u)^[b]) TiltedPositive.one
      Integrable (fun x => (f x)^11) ∧
        (∫ x, (f x)^11) ≤ C * (4433778/1000000:ℝ)^b :=
  moment_of_checks (r := row144Order11) (-144) row144Order11_checked env144_prob env144_ord_positive

theorem moment144Order12 :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ Icc (13821/18432:ℝ) (13827/18432), ∀ b : ℕ,
      let f := ((laggedTiltedTransfer (-144) u)^[b]) TiltedPositive.one
      Integrable (fun x => (f x)^12) ∧
        (∫ x, (f x)^12) ≤ C * (5391653/1000000:ℝ)^b :=
  moment_of_checks (r := row144Order12) (-144) row144Order12_checked env144_prob env144_ord_positive

end Favard.LaggedCoarsePositive
