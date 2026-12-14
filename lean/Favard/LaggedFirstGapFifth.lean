import Favard.LaggedFirstGapSpatialVerified

/-! The original-coordinate fifth moment on the first gap, from the spatial input. -/

noncomputable section
open Set MeasureTheory
namespace Favard

theorem laggedFirstGap_fifth_of_spatial (hspace : laggedFirstGapSpatialFifth) :
    ∃ K : ℝ, 0 < K ∧ ∃ d : ℕ, ∀ n : ℕ,
      (∫ t in Ioc laggedFirstGapLeft laggedFirstGapRight, exteriorT n t^5) ≤
        K*((n:ℝ)+1)^d*laggedHistoryRho^n := by
  apply history_inverse_moment_of_spatial 5
    (show 1/2 < laggedFirstGapLeft by norm_num)
    (show laggedFirstGapLeft ≤ laggedFirstGapRight by norm_num)
    (show laggedFirstGapRight ≤ 1 by norm_num)
    (show 1 ≤ laggedHistoryRho by norm_num)
  intro r hr
  obtain ⟨K,hK,hsp⟩ := hspace r hr
  refine ⟨K,hK,?_⟩
  intro z hz n
  have hsub : Icc (laggedFirstGapLeft/(1+laggedFirstGapLeft))
      (laggedFirstGapRight/(1+laggedFirstGapRight)) ⊆
      Icc (59236/138240:ℝ) (59256/138240) :=
    Icc_subset_Icc (by norm_num) (by norm_num)
  have hz' := hsub hz
  have hfun : (fun x => relativeProfile n z x) = frozenTail n z :=
    DualSpatial.transferProfile_eq_frozenTail n (show z < 1 by linarith [hz'.2])
  have heq (x : ℝ) : relativeProfile n z x = frozenTail n z x := congrFun hfun x
  simpa only [heq] using hsp z hz' n

theorem laggedFirstGap_fifth_verified :
    ∃ K : ℝ, 0 < K ∧ ∃ d : ℕ, ∀ n : ℕ,
      (∫ t in Ioc laggedFirstGapLeft laggedFirstGapRight, exteriorT n t^5) ≤
        K*((n:ℝ)+1)^d*laggedHistoryRho^n :=
  laggedFirstGap_fifth_of_spatial laggedFirstGapSpatialFifth_verified

end Favard
