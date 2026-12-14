import Favard.BalancedPositiveCertRow72Order4
import Favard.BalancedPositiveCertRow72Order5
import Favard.BalancedPositiveCertRow72Order6
import Favard.BalancedPositiveCertRow72Order7
import Favard.BalancedPositiveCertRow72Order8
import Favard.BalancedPositiveCertRow72Order9
import Favard.BalancedPositiveCertRow72Order10
import Favard.BalancedPositiveCertRow72Order11
import Favard.BalancedPositiveCertRow72Order12
import Favard.BalancedPositiveCertMoment
import Favard.BalancedHistoryMassCeil

/-! The nine sharp tag-17 moments for one balanced digit law. -/
noncomputable section
open MeasureTheory Set
namespace Favard.BalancedPositiveCert
set_option maxHeartbeats 0
set_option maxRecDepth 32768

theorem balancedEnv72_probability :
    ProbabilityBounds env72.p (TiltedPositive.balancedProb (-72)) := by
  intro d
  refine ⟨TiltedPositive.balancedProb_nonneg _ _,?_⟩
  obtain ⟨i,j⟩ := d
  have hb := BalancedRows.massCeilings_sound BalancedRows.mass72_checked i j
  change BalancedSchedule.tiltMass (-72) i j ≤
    ((ProbBounds.at ⟨155866,120189,44217,119084⟩ (i,j):ℕ):ℝ)/1000000
  fin_cases i <;> fin_cases j <;>
    simpa [BalancedRows.rowDigitMass, BalancedRows.row72, ProbBounds.at] using hb

theorem balancedMoment72Order4 :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ Icc (3/2-19/92160:ℝ) (3/2), ∀ b : ℕ,
      let f := ((BalancedSchedule.tiltTransfer u (-72))^[b]) TiltedPositive.one
      Integrable (fun x => (f x)^4) ∧
        (∫ x, (f x)^4) ≤ C * (1113728/1000000:ℝ)^b :=
  moment_of_checks (r := row72Order4) (-72) row72Order4_checked balancedEnv72_probability env72_ord_positive

theorem balancedMoment72Order5 :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ Icc (3/2-19/92160:ℝ) (3/2), ∀ b : ℕ,
      let f := ((BalancedSchedule.tiltTransfer u (-72))^[b]) TiltedPositive.one
      Integrable (fun x => (f x)^5) ∧
        (∫ x, (f x)^5) ≤ C * (1186191/1000000:ℝ)^b :=
  moment_of_checks (r := row72Order5) (-72) row72Order5_checked balancedEnv72_probability env72_ord_positive

theorem balancedMoment72Order6 :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ Icc (3/2-19/92160:ℝ) (3/2), ∀ b : ℕ,
      let f := ((BalancedSchedule.tiltTransfer u (-72))^[b]) TiltedPositive.one
      Integrable (fun x => (f x)^6) ∧
        (∫ x, (f x)^6) ≤ C * (1276437/1000000:ℝ)^b :=
  moment_of_checks (r := row72Order6) (-72) row72Order6_checked balancedEnv72_probability env72_ord_positive

theorem balancedMoment72Order7 :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ Icc (3/2-19/92160:ℝ) (3/2), ∀ b : ℕ,
      let f := ((BalancedSchedule.tiltTransfer u (-72))^[b]) TiltedPositive.one
      Integrable (fun x => (f x)^7) ∧
        (∫ x, (f x)^7) ≤ C * (1385533/1000000:ℝ)^b :=
  moment_of_checks (r := row72Order7) (-72) row72Order7_checked balancedEnv72_probability env72_ord_positive

theorem balancedMoment72Order8 :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ Icc (3/2-19/92160:ℝ) (3/2), ∀ b : ℕ,
      let f := ((BalancedSchedule.tiltTransfer u (-72))^[b]) TiltedPositive.one
      Integrable (fun x => (f x)^8) ∧
        (∫ x, (f x)^8) ≤ C * (1515060/1000000:ℝ)^b :=
  moment_of_checks (r := row72Order8) (-72) row72Order8_checked balancedEnv72_probability env72_ord_positive

theorem balancedMoment72Order9 :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ Icc (3/2-19/92160:ℝ) (3/2), ∀ b : ℕ,
      let f := ((BalancedSchedule.tiltTransfer u (-72))^[b]) TiltedPositive.one
      Integrable (fun x => (f x)^9) ∧
        (∫ x, (f x)^9) ≤ C * (1667115/1000000:ℝ)^b :=
  moment_of_checks (r := row72Order9) (-72) row72Order9_checked balancedEnv72_probability env72_ord_positive

theorem balancedMoment72Order10 :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ Icc (3/2-19/92160:ℝ) (3/2), ∀ b : ℕ,
      let f := ((BalancedSchedule.tiltTransfer u (-72))^[b]) TiltedPositive.one
      Integrable (fun x => (f x)^10) ∧
        (∫ x, (f x)^10) ≤ C * (1844320/1000000:ℝ)^b :=
  moment_of_checks (r := row72Order10) (-72) row72Order10_checked balancedEnv72_probability env72_ord_positive

theorem balancedMoment72Order11 :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ Icc (3/2-19/92160:ℝ) (3/2), ∀ b : ℕ,
      let f := ((BalancedSchedule.tiltTransfer u (-72))^[b]) TiltedPositive.one
      Integrable (fun x => (f x)^11) ∧
        (∫ x, (f x)^11) ≤ C * (2049852/1000000:ℝ)^b :=
  moment_of_checks (r := row72Order11) (-72) row72Order11_checked balancedEnv72_probability env72_ord_positive

theorem balancedMoment72Order12 :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ Icc (3/2-19/92160:ℝ) (3/2), ∀ b : ℕ,
      let f := ((BalancedSchedule.tiltTransfer u (-72))^[b]) TiltedPositive.one
      Integrable (fun x => (f x)^12) ∧
        (∫ x, (f x)^12) ≤ C * (2287483/1000000:ℝ)^b :=
  moment_of_checks (r := row72Order12) (-72) row72Order12_checked balancedEnv72_probability env72_ord_positive

end Favard.BalancedPositiveCert
