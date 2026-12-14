import Favard.BalancedHistoryWeightedBin
import Favard.TiltedPositiveAngularPaths

/-! The weighted bin reduction for the actual balanced path representation. -/
noncomputable section
open Set Finset MeasureTheory
namespace Favard.TiltedPositiveAngular

open Favard.BalancedSchedule

def tiltedFrozenIncrement (h : ℤ) (k : ℕ) (U x : ℝ) : ℝ :=
  run U (List.replicate (k+1) h) tent x - run U (List.replicate k h) tent x

def historyIncrementU (P : List ℤ) (h : ℤ) (k : ℕ) (U : ℝ) : ℝ :=
  historyRU P h (k+1) U - historyRU P h k U

private theorem run_tent_zero_outside {U : ℝ} (hU : U ∈ strip) (P : List ℤ) {x : ℝ}
    (hx : 1 ≤ |x|) : run U P tent x = 0 := by
  rw [← wordSum_follow]
  apply sum_eq_zero
  intro d _
  have hh : 1 ≤ |follow U (digits P d) x| :=
    le_of_not_gt (fun h => not_lt_of_ge hx (follow_preserves_exterior hU _ h))
  simp only [tent, max_eq_right (sub_nonpos.mpr hh), mul_zero]

private theorem historyDU_append (P Q : List ℤ) (U : ℝ) :
    historyDU (P++Q) U = (1/4)*wordSum P (fun d => run U Q tent (state d U)) := by
  unfold historyDU
  rw [run_append, ← wordSum_follow]
  rfl

private def incrementPathWeight (I : Set ℝ) (P : List ℤ) (d : Words P) : ℝ := by
  classical
  exact if active I (digits P d) then (1/4)*wordWeight P d else 0

private theorem sum_incrementPathWeight (I : Set ℝ) (P : List ℤ) :
    (∑ d : Words P, incrementPathWeight I P d) = (1/4)*activeMass I P := by
  classical
  unfold activeMass wordSum
  rw [mul_sum]
  apply sum_congr rfl
  intro d _
  by_cases h : active I (digits P d) <;> simp [incrementPathWeight,h]

/-- The history whose density normalizes the increment may end before the
prefix at which the suffix is frozen. -/
def historyAnchoredIncrementU (A P : List ℤ) (h : ℤ) (k : ℕ) (U : ℝ) : ℝ :=
  (historyDU (P++List.replicate (k+1) h) U-historyDU (P++List.replicate k h) U) / historyDU A U

theorem historyAnchoredIncrementU_self (P : List ℤ) (h : ℤ) (k : ℕ) (U : ℝ) :
    historyAnchoredIncrementU P P h k U = historyIncrementU P h k U := by
  simp [historyAnchoredIncrementU,historyIncrementU,historyRU,sub_div]

theorem historyAnchoredIncrementU_bin_square (A P : List ℤ) (h : ℤ) (k : ℕ) {I : Set ℝ}
    (hI : I ⊆ strip) (hIm : MeasurableSet I) {C : ℝ} (hC : 0 ≤ C)
    (hD : ∀ U ∈ I, 0 < historyDU A U) (hMass : ∀ U ∈ I, activeMass I P ≤ C*historyDU A U)
    (hInt : IntegrableOn (fun U => historyAnchoredIncrementU A P h k U ^ 2) I)
    {M : ℝ → ℝ} (hM : Integrable M) (hM₀ : ∀ x, 0 ≤ M x)
    (hbound : ∀ U ∈ I, ∀ x, (tiltedFrozenIncrement h k U x)^2 ≤ M x) :
    (∫ U in I, historyAnchoredIncrementU A P h k U ^ 2) ≤ (C/4)^2*((4:ℝ)^P.length)⁻¹*(∫ x, M x) := by
  classical
  choose a b hab hstate using fun d : Words P => state_affine (digits P d)
  have hstate' (d : Words P) (U : ℝ) : a d*U+b d = state (digits P d) U := (hstate d U).symm
  have hjac (d : Words P) : a d ≠ 0 ∧ |a d|⁻¹ ≤ ((4:ℝ)^P.length)⁻¹ := by
    have hd : a d ≤ -(4:ℝ)^P.length := by simpa only [digits_length] using hab d
    have hp : 0 < (4:ℝ)^P.length := by positivity
    have hn : a d < 0 := hd.trans_lt (neg_neg_of_pos hp)
    refine ⟨hn.ne, inv_anti₀ hp ?_⟩
    rw [abs_of_neg hn]
    linarith only [hd]
  apply history_weighted_affine_bin_square univ I hIm (incrementPathWeight I P) a b
    (historyDU A) (historyAnchoredIncrementU A P h k) (tiltedFrozenIncrement h k) (by positivity) (by positivity)
    _ hD _ (fun i _ => hjac i) _ hInt hM hM₀ hbound
  · intro d _
    unfold incrementPathWeight
    split
    · exact mul_nonneg (by norm_num) (wordWeight_nonneg P d)
    · exact le_rfl
  · intro U hu
    rw [sum_incrementPathWeight]
    have := mul_le_mul_of_nonneg_left (hMass U hu) (show 0 ≤ (1/4:ℝ) by norm_num)
    linarith only [this]
  · intro U hu
    simp_rw [hstate']
    unfold historyAnchoredIncrementU
    rw [historyDU_append,historyDU_append,← mul_sub]
    congr 1
    unfold wordSum
    rw [← sum_sub_distrib,mul_sum]
    apply sum_congr rfl
    intro d _
    by_cases hd : active I (digits P d)
    · simp only [incrementPathWeight,ite_eq_left hd,tiltedFrozenIncrement]
      ring
    · have hs : 1 ≤ |state (digits P d) U| := le_of_not_gt (fun h => hd ⟨U,hu,h⟩)
      have hU := hI hu
      simp only [run_tent_zero_outside hU _ hs,incrementPathWeight,ite_eq_right hd,zero_mul,sub_self,mul_zero]

/-- Actual tilted short increment on a bin, conditional on the active-mass
bound and a spatial majorant for the tilted suffix difference. -/
theorem historyIncrementU_bin_square (P : List ℤ) (h : ℤ) (k : ℕ) {I : Set ℝ}
    (hI : I ⊆ strip) (hIm : MeasurableSet I) {C : ℝ} (hC : 0 ≤ C)
    (hD : ∀ U ∈ I, 0 < historyDU P U) (hMass : ∀ U ∈ I, activeMass I P ≤ C*historyDU P U)
    (hInt : IntegrableOn (fun U => historyIncrementU P h k U ^ 2) I)
    {M : ℝ → ℝ} (hM : Integrable M) (hM₀ : ∀ x, 0 ≤ M x)
    (hbound : ∀ U ∈ I, ∀ x, (tiltedFrozenIncrement h k U x)^2 ≤ M x) :
    (∫ U in I, historyIncrementU P h k U ^ 2) ≤ (C/4)^2*((4:ℝ)^P.length)⁻¹*(∫ x, M x) := by
  simpa only [historyAnchoredIncrementU_self] using
    historyAnchoredIncrementU_bin_square P P h k hI hIm hC hD hMass
      (by simpa only [historyAnchoredIncrementU_self] using hInt) hM hM₀ hbound

end Favard.TiltedPositiveAngular
