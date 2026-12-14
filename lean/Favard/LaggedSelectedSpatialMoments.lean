import Favard.LaggedScheduleData
import Favard.LaggedCoarsePositiveMoments72
import Favard.LaggedCoarsePositiveMoments120
import Favard.LaggedCoarsePositiveMoments144

/-! Spatial moment bounds at the actual moment orders chosen by the archived J1 schedule. -/

noncomputable section
open Set MeasureTheory
namespace Favard
open LaggedSchedule BalancedSchedule LaggedCoarsePositive

private def laggedAvailableOrder (h r : ℕ) : Prop :=
  (h = 0 ∧ (r = 4 ∨ r = 5 ∨ r = 7 ∨ r = 11 ∨ r = 12)) ∨
  (h = 1 ∧ (r = 4 ∨ r = 6 ∨ r = 8 ∨ r = 12)) ∨
  (h = 2 ∧ (r = 6 ∨ r = 9 ∨ r = 12))

private instance (h r : ℕ) : Decidable (laggedAvailableOrder h r) :=
  inferInstanceAs (Decidable (_ ∨ _ ∨ _))

private theorem laggedPolicy_available (p : Fin 6) (h : Fin 4) (isLong : Bool) :
    let r := policy (layerData p) h.val isLong
    r = 0 ∨ (laggedAvailableOrder h.val r ∧
      0 < (LaggedSchedule.momentMillionths[h.val]!)[r-4]!) := by
  fin_cases p <;> fin_cases h <;> cases isLong <;> decide +kernel

abbrev laggedPolicyRho (h r : ℕ) : ℝ := ((LaggedSchedule.momentMillionths[h]!)[r-4]! : ℝ)/1000000

/-- The nonzero policy code is the order of the spatial moment of the actual opposing transfer. -/
theorem laggedSelectedMoment_cert (p : Fin 6) (h : Fin 4) (isLong : Bool)
    (hcode : policy (layerData p) h.val isLong ≠ 0) :
    let r := policy (layerData p) h.val isLong
    0 < laggedPolicyRho h.val r ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ u ∈ Icc (13821/18432:ℝ) (13827/18432), ∀ b : ℕ,
        let f := ((laggedTiltedTransfer (-(magnitude h.val:ℝ)) u)^[b]) TiltedPositive.one
        Integrable (fun x => (f x)^r) ∧
          (∫ x, (f x)^r) ≤ C * (laggedPolicyRho h.val r)^b := by
  dsimp only
  let r := policy (layerData p) h.val isLong
  change 0 < laggedPolicyRho h.val r ∧ ∃ C : ℝ, 0 ≤ C ∧
    ∀ u ∈ Icc (13821/18432:ℝ) (13827/18432), ∀ b : ℕ,
      let f := ((laggedTiltedTransfer (-(magnitude h.val:ℝ)) u)^[b]) TiltedPositive.one
      Integrable (fun x => (f x)^r) ∧ (∫ x, (f x)^r) ≤ C * (laggedPolicyRho h.val r)^b
  obtain ⟨hm, hρ⟩ := (laggedPolicy_available p h isLong).resolve_left hcode
  change laggedAvailableOrder h.val r at hm
  refine ⟨div_pos (Nat.cast_pos.mpr hρ) (by norm_num), ?_⟩
  rcases hm with ⟨hh,hr|hr|hr|hr|hr⟩ | ⟨hh,hr|hr|hr|hr⟩ | ⟨hh,hr|hr|hr⟩ <;>
    rw [hh,hr]
  · exact moment144Order4
  · exact moment144Order5
  · exact moment144Order7
  · exact moment144Order11
  · exact moment144Order12
  · exact moment120Order4
  · exact moment120Order6
  · exact moment120Order8
  · exact moment120Order12
  · exact moment72Order6
  · exact moment72Order9
  · exact moment72Order12

theorem laggedSelectedSpatialMoment (p : Fin 6) (h : Fin 4) (isLong : Bool)
    (hcode : 4 ≤ policy (layerData p) h.val isLong) :
    let r := policy (layerData p) h.val isLong
    0 < laggedPolicyRho h.val r ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ u ∈ Icc (13821/18432:ℝ) (13827/18432), ∀ b : ℕ,
        let f := ((laggedTiltedTransfer (-(magnitude h.val:ℝ)) u)^[b]) TiltedPositive.one
        Integrable (fun x => (f x)^r) ∧
          (∫ x, (f x)^r) ≤ C * (laggedPolicyRho h.val r)^b :=
  laggedSelectedMoment_cert p h isLong (by omega)

end Favard
