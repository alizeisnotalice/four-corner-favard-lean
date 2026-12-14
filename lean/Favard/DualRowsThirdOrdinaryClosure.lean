import Favard.CompactRoutes
import Favard.DualRows492To497
import Favard.DualRows535To537

/-! The ordinary third-band interval where the 46080 and 23040 meshes meet. -/
noncomputable section
open MeasureTheory Set
namespace Favard

theorem exteriorRateBound_thirdOrdinaryRows535_537_492_497 :
    exteriorRateBound (68993/69247) (4313/4327) := by
  apply exterior_rate_of_spatial_inverse (by norm_num) (by norm_num) (by norm_num)
  intro ε hε
  obtain ⟨L,hL,hleft⟩ := DualRows.inverseSquareRows535To537 hε.1 hε.2
  obtain ⟨R,hR,hright⟩ := DualRows.inverseSquareRows492To497 hε.1 hε.2
  refine ⟨L+R,add_nonneg hL hR,?_⟩
  intro z hz n
  have hlo : (68993/69247:ℝ) / (1+68993/69247) = 68993/138240 := by norm_num
  have hhi : (4313/4327:ℝ) / (1+4313/4327) = 34504/69120 := by norm_num
  have hjoin : (68996/138240:ℝ) = 34498/69120 := by norm_num
  rw [hlo,hhi] at hz
  have hz₁ : z < 1 := hz.2.trans_lt (by norm_num)
  have hfun : (fun x => relativeProfile n z x) = frozenTail n z :=
    DualSpatial.transferProfile_eq_frozenTail n hz₁
  have hbound :
      (∫ x in Icc (-1+ε) (1-ε), (frozenTail n z x)⁻¹^2) ≤
        (L+R) * (2309/2000:ℝ)^n := by
    by_cases hmid : z ≤ (68996/138240:ℝ)
    · exact (hleft z ⟨hz.1,hmid⟩ n).2.trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hR) (by positivity))
    · have hmid' : (34498/69120:ℝ) ≤ z := by
        rw [← hjoin]
        exact (lt_of_not_ge hmid).le
      exact (hright z ⟨hmid',hz.2⟩ n).2.trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hL) (by positivity))
  simpa only [hfun] using hbound

end Favard
