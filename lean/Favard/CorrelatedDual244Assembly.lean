import Favard.CorrelatedDualRow
import Favard.CorrelatedDual244Data

/-! Combine four closed adjacent panels using the shared profile and weight. -/
noncomputable section
open Set

namespace Favard.DualCorrelated

/-- The four closed panels share the same coarse profile and spatial weight. -/
theorem row244_widthFour_of_checked
    (hc₀ : Checked row244Panel0 180 115313 100000)
    (hc₁ : Checked row244Panel1 180 115313 100000)
    (hc₂ : Checked row244Panel2 180 115313 100000)
    (hc₃ : Checked row244Panel3 180 115313 100000)
    {u : ℝ} (hu : u ∈ Icc (1933/1440:ℝ) (1937/1440)) :
    DualSpatial.Row 2 u (115313/100000) (DualRows.weight row244Panel0)
      (coarseProfile row244Panel0 180) := by
  by_cases h₁ : (4320:ℝ)*u ≤ 5802
  · apply hc₀.row
    change 4320*u ∈ Icc (5799:ℝ) 5802
    exact ⟨by linarith only [hu.1],h₁⟩
  by_cases h₂ : (4320:ℝ)*u ≤ 5805
  · have h : (row244Panel1.R:ℝ)*u ∈ Icc (row244Panel1.A:ℝ) (row244Panel1.B:ℝ) := by
      change 4320*u ∈ Icc (5802:ℝ) 5805
      exact ⟨le_of_not_ge h₁,h₂⟩
    exact hc₁.row h
  by_cases h₃ : (4320:ℝ)*u ≤ 5808
  · have h : (row244Panel2.R:ℝ)*u ∈ Icc (row244Panel2.A:ℝ) (row244Panel2.B:ℝ) := by
      change 4320*u ∈ Icc (5805:ℝ) 5808
      exact ⟨le_of_not_ge h₂,h₃⟩
    exact hc₂.row h
  · have h : (row244Panel3.R:ℝ)*u ∈ Icc (row244Panel3.A:ℝ) (row244Panel3.B:ℝ) := by
      change 4320*u ∈ Icc (5808:ℝ) 5811
      exact ⟨le_of_not_ge h₃,by linarith only [hu.2]⟩
    exact hc₃.row h

#print axioms row244_widthFour_of_checked

end Favard.DualCorrelated
