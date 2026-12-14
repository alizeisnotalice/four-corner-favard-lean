import Favard.CorrelatedMiddle3Panel0
import Favard.CorrelatedMiddle3Panel1
import Favard.CorrelatedMiddle3Panel2
import Favard.CorrelatedMiddle3Panel3
import Favard.CorrelatedDualAdmissibleWeight
import Favard.CompactRoutes

/-! The fourth ordinary middle-band component has one common spline and weight. -/
noncomputable section
open MeasureTheory Set

namespace Favard.DualCorrelated

theorem middle3Row {u : ℝ} (hu : u ∈ Icc (959/720:ℝ) (961/720)) :
    DualSpatial.Row 2 u (115313/100000) (DualRows.weight middle3Panel0)
      (coarseProfile middle3Panel0 240) := by
  by_cases h₁ : (2880:ℝ)*u ≤ 3838
  · apply middle3Panel0_checked.row
    change 2880*u ∈ Icc (3836:ℝ) 3838
    exact ⟨by linarith only [hu.1],h₁⟩
  by_cases h₂ : (2880:ℝ)*u ≤ 3840
  · have h : (middle3Panel1.R:ℝ)*u ∈ Icc (middle3Panel1.A:ℝ) (middle3Panel1.B:ℝ) := by
      change 2880*u ∈ Icc (3838:ℝ) 3840
      exact ⟨le_of_not_ge h₁,h₂⟩
    exact middle3Panel1_checked.row h
  by_cases h₃ : (2880:ℝ)*u ≤ 3842
  · have h : (middle3Panel2.R:ℝ)*u ∈ Icc (middle3Panel2.A:ℝ) (middle3Panel2.B:ℝ) := by
      change 2880*u ∈ Icc (3840:ℝ) 3842
      exact ⟨le_of_not_ge h₂,h₃⟩
    exact middle3Panel2_checked.row h
  · have h : (middle3Panel3.R:ℝ)*u ∈ Icc (middle3Panel3.A:ℝ) (middle3Panel3.B:ℝ) := by
      change 2880*u ∈ Icc (3842:ℝ) 3844
      exact ⟨le_of_not_ge h₃,by linarith only [hu.2]⟩
    exact middle3Panel3_checked.row h

set_option maxHeartbeats 100000000 in
private theorem middle3Positive : weightPositive middle3Panel0 = true := by decide +kernel

/-- The component is entry 3, counting from zero, of the exact dual classifier. -/
theorem rate_middleHole3 : exteriorRateBound (959/1201) (961/1199) := by
  apply exterior_rate_of_spatial_inverse (by norm_num) (by norm_num) (by norm_num)
  intro ε hε
  obtain ⟨C,hC,hinterior⟩ :=
    DualSpatial.interior_bound 2 (weightAdmissible middle3Positive) middle3Panel0_checked.comparable
      (a₀ := 1) (by norm_num) hε.1 hε.2 (fun x _ => (weightBounds middle3Positive x).1)
  refine ⟨C,hC,?_⟩
  intro z hz n
  have hz' : z ∈ Icc (959/2160:ℝ) (961/2160) := by norm_num at hz ⊢; exact hz
  have hu : 3*z ∈ Icc (959/720:ℝ) (961/720) :=
    ⟨by linarith only [hz'.1],by linarith only [hz'.2]⟩
  have hρ : (0:ℝ) ≤ 115313/100000 := by norm_num
  have hbound := hinterior (u := 3*z) (ρ := 115313/100000)
    (by linarith only [hu.1]) (by linarith only [hu.2]) hρ (middle3Row hu) n
  have hz₁ : z < 1 := by linarith only [hz'.2]
  dsimp only at hbound
  rw [DualSpatial.L_iterate_eq_frozenTail n z hz₁] at hbound
  have hfun (x : ℝ) : relativeProfile n z x = frozenTail n z x :=
    congrFun (DualSpatial.transferProfile_eq_frozenTail n hz₁) x
  simp only [hfun]
  exact hbound.2.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hρ (by norm_num : (115313/100000:ℝ) ≤ 2309/2000) n) hC)

#print axioms middle3Row
#print axioms rate_middleHole3

end Favard.DualCorrelated
