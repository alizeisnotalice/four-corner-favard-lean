import Favard.BalancedHistoryLaw
import Favard.BalancedHistoryTransfer

/-! The two outward-rounded law enclosures refer to the actual digit weights. -/
namespace Favard.BalancedSchedule

theorem tiltPsi_eq_psi (h : ℤ) : tiltPsi h = psi h := by
  rw [tiltPsi,tiltZ_formula,psi,weight]

theorem tiltDecay_eq_decay (h : ℤ) : tiltDecay h = decay h := by
  rw [tiltDecay,tiltMass_squares,decay,weight,squares]

theorem LawBox.sound_actual {b : LawBox} {h : ℤ} {law : Law} (hv : b.Valid h law) :
    (psiLower law:ℝ) ≤ tiltPsi h ∧ tiltPsi h ≤ (psiUpper law:ℝ) ∧
      (dLower law:ℝ) ≤ tiltDecay h := by
  rw [tiltPsi_eq_psi,tiltDecay_eq_decay]
  exact LawBox.sound (b:=b) (i:=h) (law:=law) hv

end Favard.BalancedSchedule
