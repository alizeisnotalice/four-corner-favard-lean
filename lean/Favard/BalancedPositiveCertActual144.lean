import Favard.BalancedPositiveCertRow144Order4
import Favard.BalancedPositiveCertRow144Order5
import Favard.BalancedPositiveCertRow144Order6
import Favard.BalancedPositiveCertRow144Order7
import Favard.BalancedPositiveCertRow144Order8
import Favard.BalancedPositiveCertRow144Order9
import Favard.BalancedPositiveCertRow144Order10
import Favard.BalancedPositiveCertRow144Order11
import Favard.BalancedPositiveCertRow144Order12
import Favard.BalancedPositiveCertMoment
import Favard.BalancedHistoryMassCeil

/-! The nine sharp tag-17 moments for one balanced digit law. -/
noncomputable section
open MeasureTheory Set
namespace Favard.BalancedPositiveCert
set_option maxHeartbeats 0
set_option maxRecDepth 32768

theorem balancedEnv144_probability :
    ProbabilityBounds env144.p (TiltedPositive.balancedProb (-144)) := by
  intro d
  refine ⟨TiltedPositive.balancedProb_nonneg _ _,?_⟩
  obtain ⟨i,j⟩ := d
  have hb := BalancedRows.massCeilings_sound BalancedRows.mass144_checked i j
  change BalancedSchedule.tiltMass (-144) i j ≤
    ((ProbBounds.at ⟨189854,112888,38197,92351⟩ (i,j):ℕ):ℝ)/1000000
  fin_cases i <;> fin_cases j <;>
    simpa [BalancedRows.rowDigitMass, BalancedRows.row144, ProbBounds.at] using hb

theorem balancedMoment144Order4 :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ Icc (3/2-19/92160:ℝ) (3/2), ∀ b : ℕ,
      let f := ((BalancedSchedule.tiltTransfer u (-144))^[b]) TiltedPositive.one
      Integrable (fun x => (f x)^4) ∧
        (∫ x, (f x)^4) ≤ C * (1400074/1000000:ℝ)^b :=
  moment_of_checks (r := row144Order4) (-144) row144Order4_checked balancedEnv144_probability env144_ord_positive

theorem balancedMoment144Order5 :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ Icc (3/2-19/92160:ℝ) (3/2), ∀ b : ℕ,
      let f := ((BalancedSchedule.tiltTransfer u (-144))^[b]) TiltedPositive.one
      Integrable (fun x => (f x)^5) ∧
        (∫ x, (f x)^5) ≤ C * (1665307/1000000:ℝ)^b :=
  moment_of_checks (r := row144Order5) (-144) row144Order5_checked balancedEnv144_probability env144_ord_positive

theorem balancedMoment144Order6 :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ Icc (3/2-19/92160:ℝ) (3/2), ∀ b : ℕ,
      let f := ((BalancedSchedule.tiltTransfer u (-144))^[b]) TiltedPositive.one
      Integrable (fun x => (f x)^6) ∧
        (∫ x, (f x)^6) ≤ C * (2014151/1000000:ℝ)^b :=
  moment_of_checks (r := row144Order6) (-144) row144Order6_checked balancedEnv144_probability env144_ord_positive

theorem balancedMoment144Order7 :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ Icc (3/2-19/92160:ℝ) (3/2), ∀ b : ℕ,
      let f := ((BalancedSchedule.tiltTransfer u (-144))^[b]) TiltedPositive.one
      Integrable (fun x => (f x)^7) ∧
        (∫ x, (f x)^7) ≤ C * (2466522/1000000:ℝ)^b :=
  moment_of_checks (r := row144Order7) (-144) row144Order7_checked balancedEnv144_probability env144_ord_positive

theorem balancedMoment144Order8 :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ Icc (3/2-19/92160:ℝ) (3/2), ∀ b : ℕ,
      let f := ((BalancedSchedule.tiltTransfer u (-144))^[b]) TiltedPositive.one
      Integrable (fun x => (f x)^8) ∧
        (∫ x, (f x)^8) ≤ C * (3049196/1000000:ℝ)^b :=
  moment_of_checks (r := row144Order8) (-144) row144Order8_checked balancedEnv144_probability env144_ord_positive

theorem balancedMoment144Order9 :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ Icc (3/2-19/92160:ℝ) (3/2), ∀ b : ℕ,
      let f := ((BalancedSchedule.tiltTransfer u (-144))^[b]) TiltedPositive.one
      Integrable (fun x => (f x)^9) ∧
        (∫ x, (f x)^9) ≤ C * (3797224/1000000:ℝ)^b :=
  moment_of_checks (r := row144Order9) (-144) row144Order9_checked balancedEnv144_probability env144_ord_positive

theorem balancedMoment144Order10 :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ Icc (3/2-19/92160:ℝ) (3/2), ∀ b : ℕ,
      let f := ((BalancedSchedule.tiltTransfer u (-144))^[b]) TiltedPositive.one
      Integrable (fun x => (f x)^10) ∧
        (∫ x, (f x)^10) ≤ C * (4755999/1000000:ℝ)^b :=
  moment_of_checks (r := row144Order10) (-144) row144Order10_checked balancedEnv144_probability env144_ord_positive

theorem balancedMoment144Order11 :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ Icc (3/2-19/92160:ℝ) (3/2), ∀ b : ℕ,
      let f := ((BalancedSchedule.tiltTransfer u (-144))^[b]) TiltedPositive.one
      Integrable (fun x => (f x)^11) ∧
        (∫ x, (f x)^11) ≤ C * (5984125/1000000:ℝ)^b :=
  moment_of_checks (r := row144Order11) (-144) row144Order11_checked balancedEnv144_probability env144_ord_positive

theorem balancedMoment144Order12 :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ Icc (3/2-19/92160:ℝ) (3/2), ∀ b : ℕ,
      let f := ((BalancedSchedule.tiltTransfer u (-144))^[b]) TiltedPositive.one
      Integrable (fun x => (f x)^12) ∧
        (∫ x, (f x)^12) ≤ C * (7556777/1000000:ℝ)^b :=
  moment_of_checks (r := row144Order12) (-144) row144Order12_checked balancedEnv144_probability env144_ord_positive

end Favard.BalancedPositiveCert
