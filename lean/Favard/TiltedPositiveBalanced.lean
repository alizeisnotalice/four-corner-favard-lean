import Favard.TiltedPositiveLaws
import Favard.BalancedUpperActual

/-! Positive moments obtained directly from the three certified balanced upper
profiles using the constant weight. -/

noncomputable section
open MeasureTheory Set
namespace Favard.TiltedPositive

open BalancedRows

/-- The prefactor depends on the fixed comparison profile, independently of the angle. -/
def balancedProfileConstant (q : ℕ) (r : UpperRow) : ℝ :=
  4294967296^q * J q (fun _ => 1) (operatorProfile r) one

private theorem balanced_moment_of_profile (q b : ℕ) (h : ℤ) (r : UpperRow)
    (hr : knotPositive r) {δ ν : ℝ} (hδ : δ ∈ Icc (0 : ℝ) (19/92160))
    (hupper : ∀ x, BalancedSchedule.tiltTransfer (3/2-δ) h (operatorProfile r) x ≤
      Real.exp ν * operatorProfile r x) :
    let f := ((BalancedSchedule.tiltTransfer (3/2-δ) h)^[b]) one
    Integrable (fun x => (f x)^(q+1)) ∧
      (∫ x, (f x)^(q+1)) ≤ balancedProfileConstant q r * (Real.exp ν^q)^b := by
  obtain ⟨hMeas,hBound,hLo,hVanish⟩ := profile_controls r hr
  have hU : 3/2-δ ∈ Icc (0 : ℝ) 3 := ⟨by linarith only [hδ.2], by linarith only [hδ.1]⟩
  have hg : Profile (operatorProfile r) := by
    refine ⟨⟨hMeas, fun x => (hBound x).1, 4294967296, fun x => (hBound x).2⟩, ?_⟩
    exact fun x hx => hVanish x (lt_of_not_ge fun hx' => hx (abs_le.mp hx'))
  exact balanced_moment_le_of_upper q b h hU hg one_pos (fun x hx => hLo x (abs_le.mpr hx))
    (show (0:ℝ) ≤ 4294967296 by norm_num) (fun x _ => (hBound x).2) (Real.exp_pos ν).le hupper

theorem balanced_moment_144 (q b : ℕ) {δ : ℝ} (hδ : δ ∈ Icc (0 : ℝ) (19/92160)) :
    let f := ((BalancedSchedule.tiltTransfer (3/2-δ) (-144))^[b]) one
    Integrable (fun x => (f x)^(q+1)) ∧
      (∫ x, (f x)^(q+1)) ≤ balancedProfileConstant q row144 * (Real.exp (29/100)^q)^b :=
  balanced_moment_of_profile q b (-144) row144 positive144_checked hδ (actualUpper144 hδ)

theorem balanced_moment_120 (q b : ℕ) {δ : ℝ} (hδ : δ ∈ Icc (0 : ℝ) (19/92160)) :
    let f := ((BalancedSchedule.tiltTransfer (3/2-δ) (-120))^[b]) one
    Integrable (fun x => (f x)^(q+1)) ∧
      (∫ x, (f x)^(q+1)) ≤ balancedProfileConstant q row120 * (Real.exp (6/25)^q)^b :=
  balanced_moment_of_profile q b (-120) row120 positive120_checked hδ (actualUpper120 hδ)

theorem balanced_moment_72 (q b : ℕ) {δ : ℝ} (hδ : δ ∈ Icc (0 : ℝ) (19/92160)) :
    let f := ((BalancedSchedule.tiltTransfer (3/2-δ) (-72))^[b]) one
    Integrable (fun x => (f x)^(q+1)) ∧
      (∫ x, (f x)^(q+1)) ≤ balancedProfileConstant q row72 * (Real.exp (3/20)^q)^b :=
  balanced_moment_of_profile q b (-72) row72 positive72_checked hδ (actualUpper72 hδ)

end Favard.TiltedPositive
