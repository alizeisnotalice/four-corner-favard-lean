import Favard.BalancedHistoryLastVisitPaths
import Favard.BalancedHistoryTailMass

/-! Sum the last-visit classes, separating the interior prefix and its outer tail. -/
noncomputable section
open Set Finset Classical
namespace Favard.TiltedPositiveAngular
open Favard.TiltedPositive Favard.BalancedSchedule

def interiorMass (P : List ℤ) (U : ℝ) : ℝ :=
  wordSum P (fun d => if |state d U| ≤ 13/16 then 1 else 0)

def lastVisitMass (P : List ℤ) (U : ℝ) (j : ℕ) : ℝ :=
  wordSum P (fun d => if lastVisitEvent U d j then 1 else 0)

theorem interiorMass_nonneg (P : List ℤ) (U : ℝ) : 0 ≤ interiorMass P U :=
  wordSum_nonneg P fun _ _ => by split <;> norm_num

theorem activeMass_le_lastVisitSum (P : List ℤ) {S : Set ℝ} {U : ℝ}
    (hS : S ⊆ strip) (hU : U ∈ S)
    (hdiam : ∀ u ∈ S, ∀ v ∈ S, |u-v| ≤ 3/(128*(4:ℝ)^P.length)) :
    activeMass S P ≤ ∑ j ∈ range (P.length+1), lastVisitMass P U j := by
  unfold activeMass
  calc
    _ ≤ wordSum P (fun d => ∑ j ∈ range (P.length+1),
        if lastVisitEvent U d j then 1 else 0) := by
      apply wordSum_mono
      intro d hd
      by_cases ha : active S d
      · obtain ⟨j,hj,hvisit⟩ := active_lastVisit hS hU ha (by simpa only [hd] using hdiam)
        have hj' := mem_range.mpr (show j < P.length+1 by omega)
        have h := single_le_sum (f:=fun k => if lastVisitEvent U d k then (1:ℝ) else 0)
          (fun k _ => by split <;> norm_num) hj'
        simpa only [ite_eq_left ha,ite_eq_left hvisit] using h
      · rw [ite_eq_right ha]
        exact sum_nonneg (fun _ _ => by split <;> norm_num)
    _ = _ := by
      simp only [lastVisitMass,wordSum,mul_sum]
      exact Finset.sum_comm

theorem lastVisitMass_append (P Q : List ℤ) (U : ℝ) :
    lastVisitMass (P++Q) U P.length =
      interiorMass P U * wordSum Q (fun e => if extremalTail (e.drop 1) then 1 else 0) := by
  let B := wordSum Q (fun e => if extremalTail (e.drop 1) then 1 else 0)
  unfold lastVisitMass
  rw [wordSum_append]
  calc
    _ = wordSum P (fun d => (if |state d U| ≤ 13/16 then (1:ℝ) else 0)*B) := by
      apply wordSum_congr_length
      intro d hd
      rw [show B = wordSum Q _ by rfl,← wordSum_smul]
      apply wordSum_congr_length
      intro e _
      have ht : (d++e).take P.length = d := List.take_left' hd
      have hdrop : (d++e).drop (P.length+1) = e.drop 1 := by
        rw [← List.drop_drop, List.drop_left' hd]
      unfold lastVisitEvent extremalTail
      rw [ht,hdrop,List.length_drop]
      rw [show (d++e).length-(P.length+1) = e.length-1 by simp only [List.length_append,hd]; omega]
      by_cases hi : |state d U| ≤ 13/16 <;> simp [hi]
    _ = _ := by
      simp_rw [mul_comm _ B]
      rw [wordSum_smul]
      exact mul_comm _ _

theorem interiorMass_lower_run (P Q : List ℤ) {U eta tau sigma : ℝ} {g : ℝ → ℝ}
    (htau : 0 ≤ tau) (hg : 0 ≤ g)
    (hfg : ∀ᵐ x ∂MeasureTheory.volume, tau*g x ≤ tent x)
    (hflat : ∀ᵐ x ∂MeasureTheory.volume, Real.exp (-eta)*g x ≤ tiltTransfer U 0 g x)
    (hInterior : ∀ x ∈ Ioo (-7/8:ℝ) (7/8), sigma ≤ g x)
    (hQ : ∀ h ∈ Q, 0 ≤ h) :
    (tau*(Q.map (flatLowerWeight eta)).prod)*sigma*interiorMass P U ≤ 4*historyDU (P++Q) U := by
  have hcont : Continuous tent := by unfold tent; fun_prop
  have hlow := run_flat_lower_on_open isOpen_Ioo htau hg hcont hfg hflat hInterior hQ
  unfold interiorMass historyDU
  rw [← mul_assoc (4:ℝ),show (4:ℝ)*(1/4)=1 by norm_num,one_mul,run_append,← wordSum_follow,← wordSum_smul]
  apply wordSum_mono
  intro d _
  by_cases h : |state d U| ≤ 13/16
  · rw [ite_eq_left h,mul_one]
    apply hlow
    change state d U ∈ Ioo (-7/8:ℝ) (7/8)
    have hh := abs_le.mp h
    exact ⟨by linarith only [hh.1],by linarith only [hh.2]⟩
  · rw [ite_eq_right h,mul_zero]
    exact run_nonneg _ Q (fun x => le_max_right _ _) _

end Favard.TiltedPositiveAngular
