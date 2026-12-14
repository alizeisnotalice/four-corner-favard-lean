import Favard.CorrelatedDual244Admissibility
import Favard.CompactRoutes

/-! The shared inverse-square witness in the original slope coordinate. -/
noncomputable section
open MeasureTheory Set

namespace Favard.DualCorrelated

theorem row244_exteriorRateBound :
    exteriorRateBound (1933/(4320-1933)) (1937/(4320-1937)) := by
  apply exterior_rate_of_spatial_inverse (by norm_num) (by norm_num) (by norm_num)
  intro ε hε
  obtain ⟨C,hC,hinterior⟩ :=
    DualSpatial.interior_bound 2 row244_weight_ok row244_profile_comparable
      (a₀ := 1) (by norm_num) hε.1 hε.2 (fun x _ => (row244_weight_bounds x).1)
  refine ⟨C,hC,?_⟩
  intro z hz n
  have hz' : z ∈ Icc (1933/4320:ℝ) (1937/4320) := by norm_num at hz ⊢; exact hz
  have hu : 3*z ∈ Icc (1933/1440:ℝ) (1937/1440) :=
    ⟨by linarith only [hz'.1],by linarith only [hz'.2]⟩
  have hρ : (0:ℝ) ≤ 115313/100000 := by norm_num
  have hbound := hinterior (u := 3*z) (ρ := 115313/100000)
    (by linarith only [hu.1]) (by linarith only [hu.2]) hρ (row244_widthFour hu) n
  have hz₁ : z < 1 := by linarith only [hz'.2]
  dsimp only at hbound
  rw [DualSpatial.L_iterate_eq_frozenTail n z hz₁] at hbound
  have hfun (x : ℝ) : relativeProfile n z x = frozenTail n z x :=
    congrFun (DualSpatial.transferProfile_eq_frozenTail n hz₁) x
  simp only [hfun]
  exact hbound.2.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hρ (by norm_num : (115313/100000:ℝ) ≤ 2309/2000) n) hC)

#print axioms row244_exteriorRateBound

end Favard.DualCorrelated
