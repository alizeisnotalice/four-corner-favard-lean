import Favard.LaggedCoarsePositiveMoment
import Favard.LaggedOpposingWeights
import Favard.LaggedCoarsePositiveRow120Order4
import Favard.LaggedCoarsePositiveRow120Order6
import Favard.LaggedCoarsePositiveRow120Order8
import Favard.LaggedCoarsePositiveRow120Order12

/-! The spatial moment bounds used for this law in the archived J1 schedule. -/
noncomputable section
open Set MeasureTheory
namespace Favard.LaggedCoarsePositive
set_option maxHeartbeats 0
set_option maxRecDepth 32768

theorem env120_prob : ProbabilityBounds env120.p (fun d : Digit => laggedTiltProb (-120) d.1 d.2) := by
  rintro ⟨i,j⟩
  refine ⟨(laggedTiltProb_pos _ _ _).le, (LaggedSpatial.opposingBound_five i j).trans ?_⟩
  fin_cases i <;> fin_cases j <;> norm_num [env120, ProbBounds.at, LaggedSpatial.opposingBound, unit]


theorem moment120Order4 :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ Icc (13821/18432:ℝ) (13827/18432), ∀ b : ℕ,
      let f := ((laggedTiltedTransfer (-120) u)^[b]) TiltedPositive.one
      Integrable (fun x => (f x)^4) ∧
        (∫ x, (f x)^4) ≤ C * (1195691/1000000:ℝ)^b :=
  moment_of_checks (r := row120Order4) (-120) row120Order4_checked env120_prob env120_ord_positive

theorem moment120Order6 :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ Icc (13821/18432:ℝ) (13827/18432), ∀ b : ℕ,
      let f := ((laggedTiltedTransfer (-120) u)^[b]) TiltedPositive.one
      Integrable (fun x => (f x)^6) ∧
        (∫ x, (f x)^6) ≤ C * (1505789/1000000:ℝ)^b :=
  moment_of_checks (r := row120Order6) (-120) row120Order6_checked env120_prob env120_ord_positive

theorem moment120Order8 :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ Icc (13821/18432:ℝ) (13827/18432), ∀ b : ℕ,
      let f := ((laggedTiltedTransfer (-120) u)^[b]) TiltedPositive.one
      Integrable (fun x => (f x)^8) ∧
        (∫ x, (f x)^8) ≤ C * (1995513/1000000:ℝ)^b :=
  moment_of_checks (r := row120Order8) (-120) row120Order8_checked env120_prob env120_ord_positive

theorem moment120Order12 :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ Icc (13821/18432:ℝ) (13827/18432), ∀ b : ℕ,
      let f := ((laggedTiltedTransfer (-120) u)^[b]) TiltedPositive.one
      Integrable (fun x => (f x)^12) ∧
        (∫ x, (f x)^12) ≤ C * (3748649/1000000:ℝ)^b :=
  moment_of_checks (r := row120Order12) (-120) row120Order12_checked env120_prob env120_ord_positive

end Favard.LaggedCoarsePositive
