import Favard.LaggedHistoryShift
import Favard.LaggedGeometry
import Favard.BalancedHistoryInverse
import Favard.DualSpatial

/-! The actual delayed-coordinate comparison and the enlarged original spatial
row give the first-gap history moment once the conditional lower runs are supplied. -/

noncomputable section
open Set MeasureTheory
namespace Favard

abbrev laggedFirstGapLeft : ℝ := 14809/19751
abbrev laggedFirstGapRight : ℝ := 118511/157969

def laggedFirstGapLowerRuns : Prop :=
  ∃ L ≥ (1:ℝ), ∃ C ≥ (0:ℝ), ∃ (d : ℕ) (W : ℝ), 0 ≤ W ∧
    laggedHistoryLowerRunInput laggedFirstGapLeft laggedFirstGapRight L C W d
      (fun n t => laggedT n (laggedU t)) (fun n t => laggedRate n (laggedU t))

def laggedFirstGapSpatialFifth : Prop :=
  ∀ r ∈ Ioo (0:ℝ) 1, ∃ K ≥ 0, ∀ z ∈ Icc (59236/138240:ℝ) (59256/138240), ∀ n : ℕ,
    (∫ x in Icc (-1+r) (1-r), (frozenTail n z x)⁻¹^5) ≤ K*laggedHistoryRho^n

/-- Conditional first-gap moment with the finite spatial and mixed-law inputs
in the exact coordinates used by the archived schedule. -/
theorem laggedFirstGap_moment_of_spatial_and_runs
    (hspace : laggedFirstGapSpatialFifth) (hrun : laggedFirstGapLowerRuns) :
    delayedHistoryMomentInput laggedFirstGapLeft laggedFirstGapRight := by
  have ha : 1/2 < laggedFirstGapLeft := by norm_num
  have hab : laggedFirstGapLeft ≤ laggedFirstGapRight := by norm_num
  have hb : laggedFirstGapRight ≤ 1 := by norm_num
  obtain ⟨L,hL,C,hC,d,W,hW,hrun⟩ := hrun
  obtain ⟨K,hK,e,hfifth⟩ := history_inverse_moment_of_spatial 5 ha hab hb
    (show 1 ≤ laggedHistoryRho by norm_num) (by
      intro r hr
      obtain ⟨K,hK,hsp⟩ := hspace r hr
      refine ⟨K,hK,?_⟩
      intro z hz n
      have hz' : z ∈ Icc (59236/138240:ℝ) (59256/138240) := by
        have hsub : Icc (laggedFirstGapLeft/(1+laggedFirstGapLeft))
            (laggedFirstGapRight/(1+laggedFirstGapRight)) ⊆
            Icc (59236/138240:ℝ) (59256/138240) :=
          Icc_subset_Icc (by norm_num) (by norm_num)
        exact hsub hz
      have hfun : (fun x => relativeProfile n z x) = frozenTail n z :=
        DualSpatial.transferProfile_eq_frozenTail n (show z < 1 by linarith [hz'.2])
      have heq (x : ℝ) : relativeProfile n z x = frozenTail n z x := congrFun hfun x
      simpa only [heq] using hsp z hz' n)
  have hcoeff (n k : ℕ) (hk : k ≤ max d e) : ((n:ℝ)+1)^k ≤ ((n:ℝ)+1)^(max d e) :=
    pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α:=ℝ) n]) hk
  have hright (t : ℝ) (ht : t ∈ Ioc laggedFirstGapLeft laggedFirstGapRight) :
      t ∈ Icc (14809/19751:ℝ) (118511/157969) := Ioc_subset_Icc_self ht
  apply laggedHistory_moment_of_lower_runs ha hab hb (C:=C+K) (d:=max d e) hL (add_nonneg hC hK.le) hW
    (fun n t ht => exteriorT_compare_laggedT n (hright t ht))
    (fun n t ht => energyIncrement_compare_laggedRate n (hright t ht))
  · intro n
    exact (hfifth n).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul (le_add_of_nonneg_left hC) (hcoeff n e (le_max_right _ _)) (by positivity)
        (add_nonneg hC hK.le)) (by positivity))
  · intro n w hw
    obtain ⟨bad,hbad,hgood⟩ := hrun n w hw
    refine ⟨bad,fun i => (hbad i).trans ?_,hgood⟩
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (le_add_of_nonneg_right hK.le) (hcoeff n d (le_max_left _ _)) (by positivity)
        (add_nonneg hC hK.le)) (Real.exp_pos _).le

end Favard
