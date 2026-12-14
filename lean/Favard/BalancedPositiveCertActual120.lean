import Favard.BalancedPositiveCertRow120Order4
import Favard.BalancedPositiveCertRow120Order5
import Favard.BalancedPositiveCertRow120Order6
import Favard.BalancedPositiveCertRow120Order7
import Favard.BalancedPositiveCertRow120Order8
import Favard.BalancedPositiveCertRow120Order9
import Favard.BalancedPositiveCertRow120Order10
import Favard.BalancedPositiveCertRow120Order11
import Favard.BalancedPositiveCertRow120Order12
import Favard.BalancedPositiveCertMoment
import Favard.BalancedHistoryMassCeil

/-! The nine sharp tag-17 moments for one balanced digit law. -/
noncomputable section
open MeasureTheory Set
namespace Favard.BalancedPositiveCert
set_option maxHeartbeats 0
set_option maxRecDepth 32768

theorem balancedEnv120_probability :
    ProbabilityBounds env120.p (TiltedPositive.balancedProb (-120)) := by
  intro d
  refine ⟨TiltedPositive.balancedProb_nonneg _ _,?_⟩
  obtain ⟨i,j⟩ := d
  have hb := BalancedRows.massCeilings_sound BalancedRows.mass120_checked i j
  change BalancedSchedule.tiltMass (-120) i j ≤
    ((ProbBounds.at ⟨178243,115577,40213,100785⟩ (i,j):ℕ):ℝ)/1000000
  fin_cases i <;> fin_cases j <;>
    simpa [BalancedRows.rowDigitMass, BalancedRows.row120, ProbBounds.at] using hb

theorem balancedMoment120Order4 :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ Icc (3/2-19/92160:ℝ) (3/2), ∀ b : ℕ,
      let f := ((BalancedSchedule.tiltTransfer u (-120))^[b]) TiltedPositive.one
      Integrable (fun x => (f x)^4) ∧
        (∫ x, (f x)^4) ≤ C * (1287563/1000000:ℝ)^b :=
  moment_of_checks (r := row120Order4) (-120) row120Order4_checked balancedEnv120_probability env120_ord_positive

theorem balancedMoment120Order5 :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ Icc (3/2-19/92160:ℝ) (3/2), ∀ b : ℕ,
      let f := ((BalancedSchedule.tiltTransfer u (-120))^[b]) TiltedPositive.one
      Integrable (fun x => (f x)^5) ∧
        (∫ x, (f x)^5) ≤ C * (1474716/1000000:ℝ)^b :=
  moment_of_checks (r := row120Order5) (-120) row120Order5_checked balancedEnv120_probability env120_ord_positive

theorem balancedMoment120Order6 :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ Icc (3/2-19/92160:ℝ) (3/2), ∀ b : ℕ,
      let f := ((BalancedSchedule.tiltTransfer u (-120))^[b]) TiltedPositive.one
      Integrable (fun x => (f x)^6) ∧
        (∫ x, (f x)^6) ≤ C * (1715249/1000000:ℝ)^b :=
  moment_of_checks (r := row120Order6) (-120) row120Order6_checked balancedEnv120_probability env120_ord_positive

theorem balancedMoment120Order7 :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ Icc (3/2-19/92160:ℝ) (3/2), ∀ b : ℕ,
      let f := ((BalancedSchedule.tiltTransfer u (-120))^[b]) TiltedPositive.one
      Integrable (fun x => (f x)^7) ∧
        (∫ x, (f x)^7) ≤ C * (2018677/1000000:ℝ)^b :=
  moment_of_checks (r := row120Order7) (-120) row120Order7_checked balancedEnv120_probability env120_ord_positive

theorem balancedMoment120Order8 :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ Icc (3/2-19/92160:ℝ) (3/2), ∀ b : ℕ,
      let f := ((BalancedSchedule.tiltTransfer u (-120))^[b]) TiltedPositive.one
      Integrable (fun x => (f x)^8) ∧
        (∫ x, (f x)^8) ≤ C * (2397786/1000000:ℝ)^b :=
  moment_of_checks (r := row120Order8) (-120) row120Order8_checked balancedEnv120_probability env120_ord_positive

theorem balancedMoment120Order9 :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ Icc (3/2-19/92160:ℝ) (3/2), ∀ b : ℕ,
      let f := ((BalancedSchedule.tiltTransfer u (-120))^[b]) TiltedPositive.one
      Integrable (fun x => (f x)^9) ∧
        (∫ x, (f x)^9) ≤ C * (2869027/1000000:ℝ)^b :=
  moment_of_checks (r := row120Order9) (-120) row120Order9_checked balancedEnv120_probability env120_ord_positive

theorem balancedMoment120Order10 :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ Icc (3/2-19/92160:ℝ) (3/2), ∀ b : ℕ,
      let f := ((BalancedSchedule.tiltTransfer u (-120))^[b]) TiltedPositive.one
      Integrable (fun x => (f x)^10) ∧
        (∫ x, (f x)^10) ≤ C * (3453146/1000000:ℝ)^b :=
  moment_of_checks (r := row120Order10) (-120) row120Order10_checked balancedEnv120_probability env120_ord_positive

theorem balancedMoment120Order11 :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ Icc (3/2-19/92160:ℝ) (3/2), ∀ b : ℕ,
      let f := ((BalancedSchedule.tiltTransfer u (-120))^[b]) TiltedPositive.one
      Integrable (fun x => (f x)^11) ∧
        (∫ x, (f x)^11) ≤ C * (4176081/1000000:ℝ)^b :=
  moment_of_checks (r := row120Order11) (-120) row120Order11_checked balancedEnv120_probability env120_ord_positive

theorem balancedMoment120Order12 :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u ∈ Icc (3/2-19/92160:ℝ) (3/2), ∀ b : ℕ,
      let f := ((BalancedSchedule.tiltTransfer u (-120))^[b]) TiltedPositive.one
      Integrable (fun x => (f x)^12) ∧
        (∫ x, (f x)^12) ≤ C * (5070113/1000000:ℝ)^b :=
  moment_of_checks (r := row120Order12) (-120) row120Order12_checked balancedEnv120_probability env120_ord_positive

end Favard.BalancedPositiveCert
