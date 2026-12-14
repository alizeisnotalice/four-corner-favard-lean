import Favard.AdjacentDualPrefix

/-! Assemble four checked templates after fixing their metadata, independently of their literal size. -/

noncomputable section
namespace Favard

open DualRows in
theorem spatialInverseSquareBound_of_four_final_rows
    (r₀ r₁ r₂ r₃ : Template)
    (hc₀ : Checked r₀) (hc₁ : Checked r₁) (hc₂ : Checked r₂) (hc₃ : Checked r₃)
    (hs₀ : r₀.R = 92160 ∧ r₀.A = 118468 ∧ r₀.B = 118469)
    (hs₁ : r₁.R = 92160 ∧ r₁.A = 118469 ∧ r₁.B = 118470)
    (hs₂ : r₂.R = 92160 ∧ r₂.A = 118470 ∧ r₂.B = 118471)
    (hs₃ : r₃.R = 92160 ∧ r₃.A = 118471 ∧ r₃.B = 118472) :
    spatialInverseSquareBound (118468/276480) (118472/276480) := by
  let r : Fin 4 → Template := ![r₀, r₁, r₂, r₃]
  have hc : ∀ i, Checked (r i) := by
    intro i
    fin_cases i
    · exact hc₀
    · exact hc₁
    · exact hc₂
    · exact hc₃
  have hs : ∀ i, (r i).R = 92160 ∧ (r i).A = 118468 + i.val ∧
      (r i).B = 118468 + i.val + 1 := by
    intro i
    fin_cases i
    · exact hs₀
    · exact hs₁
    · exact hs₂
    · exact hs₃
  have h := @spatialInverseSquareBound_of_consecutive_rows 92160 118468 3 (by decide) r hc hs
  change spatialInverseSquareBound ((118468 : ℝ) / (3 * 92160))
    ((118468 + 3 + 1) / (3 * 92160)) at h
  rw [show (118468 : ℝ) / (3 * 92160) = 118468/276480 by norm_num,
      show (118468 + 3 + 1 : ℝ) / (3 * 92160) = 118472/276480 by norm_num] at h
  exact @h

theorem exteriorRateBound_of_final_spatialInverseSquareBound
    (h : spatialInverseSquareBound (118468/276480) (118472/276480)) :
    exteriorRateBound (29617/39503) (14809/19751) :=
  exteriorRateBound_of_spatialInverseSquareBound (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) h

end Favard
