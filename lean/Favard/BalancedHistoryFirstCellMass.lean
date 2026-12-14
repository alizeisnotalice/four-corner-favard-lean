import Favard.BalancedHistoryRunUpper
import Favard.BalancedFlatCompactActual
import Favard.BalancedUpperActual
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Instantiate the active-mass comparison on the first flat spatial cell. -/
set_option maxRecDepth 4096

noncomputable section
open Set MeasureTheory Filter
namespace Favard.TiltedPositiveAngular
open Favard.BalancedSchedule

def balancedExtremeMin : ℝ :=
  (Finset.Icc (-192:ℤ) 192).inf' ⟨0,by decide⟩ extremeWeight

theorem balancedExtremeMin_pos : 0 < balancedExtremeMin := by
  unfold balancedExtremeMin
  apply (Finset.lt_inf'_iff _).mpr
  intro h _
  exact extremeWeight_pos h

theorem balancedExtremeMin_le {h : ℤ} (h₀ : -192 ≤ h) (h₁ : h ≤ 192) :
    balancedExtremeMin ≤ extremeWeight h :=
  Finset.inf'_le extremeWeight (Finset.mem_Icc.mpr ⟨h₀,h₁⟩)

private theorem first_eta_lt : Real.exp (331/1000000:ℝ)/2 < 1 := by
  have h : (331/1000000:ℝ) < Real.log 2 := (by norm_num : (331/1000000:ℝ) <
    0.6931471803).trans Real.log_two_gt_d9
  have he := Real.exp_lt_exp.mpr h
  rw [Real.exp_log (by norm_num : (0:ℝ) < 2)] at he
  linarith only [he]

theorem first_cell_flat_lower_test {δ : ℝ} (h₀ : 0 ≤ δ) (h₁ : δ ≤ 1/16777216) :
    ∃ g, FlatLowerTest (3/2-δ) (331/1000000) (1/(4:ℝ)^20) (1/3) g := by
  obtain ⟨lo,_,_,_,_,hlo,hInt,_,_,_,hOp⟩ :=
    Favard.BalancedRows.FlatCompact.first_cell_tests h₀ h₁
  refine ⟨lo, by positivity, by norm_num, fun x => (hlo x).1, ?_, ?_, ?_⟩
  · apply Eventually.of_forall
    intro x
    rw [one_div_mul_eq_div, div_le_iff₀ (by positivity : (0:ℝ) < 4^20)]
    simpa [Favard.BalancedRows.FlatCompact.triangle,tent,mul_comm] using (hlo x).2
  · exact Eventually.of_forall (fun x => (hOp x).1)
  · intro x hx
    have hx' : -(7/8:ℝ) < x ∧ x < 7/8 := by simpa only [mem_Ioo,neg_div] using hx
    exact hInt x (abs_lt.mpr hx').le

private theorem first_cell_run_flat_upper {δ : ℝ} (h₀ : 0 ≤ δ) (h₁ : δ ≤ 1/16777216)
    (b : ℕ) (x : ℝ) :
    run (3/2-δ) (List.replicate b 0) tent x ≤ (2:ℝ)^20*Real.exp ((331/1000000)*b) := by
  obtain ⟨_,hi,_,_,_,_,_,hhi,hInt,_,hOp⟩ :=
    Favard.BalancedRows.FlatCompact.first_cell_tests h₀ h₁
  have ht (y : ℝ) : tent y ≤ (2:ℝ)^20*hi y := by
    by_cases hy : |y| ≤ 1
    · calc
        tent y ≤ 1 := max_le (sub_le_self _ (abs_nonneg _)) (by norm_num)
        _ = (2:ℝ)^20*(1/2)^20 := by norm_num
        _ ≤ _ := mul_le_mul_of_nonneg_left (hInt y hy) (by positivity)
    · have he : tent y = 0 := max_eq_right (sub_nonpos.mpr (le_of_not_ge hy))
      rw [he]
      exact mul_nonneg (by positivity) (hhi y).1
  simpa only [mul_one] using run_tent_le_of_upper_test (a:=(2:ℝ)^20) (B:=1)
    (by positivity) (Eventually.of_forall ht) (Eventually.of_forall (fun y => (hOp y).2))
    (Eventually.of_forall (fun y => (hhi y).2)) b x

theorem balanced_run_negative_upper {δ : ℝ} (hδ : δ ∈ Icc 0 (19/92160))
    (b : ℕ) (x : ℝ) :
    (run (3/2-δ) (List.replicate b (-144)) tent x ≤ 4294967296*Real.exp ((29/100)*b)) ∧
    (run (3/2-δ) (List.replicate b (-120)) tent x ≤ 4294967296*Real.exp ((6/25)*b)) ∧
    (run (3/2-δ) (List.replicate b (-72)) tent x ≤ 4294967296*Real.exp ((3/20)*b)) := by
  open Favard.BalancedRows in
  have hrun (r : Favard.BalancedRows.UpperRow) (h : ℤ) (nu : ℝ)
      (hk : knotPositive r) (hs : ∀ y, tiltTransfer (3/2-δ) h (operatorProfile r) y ≤
        Real.exp nu*operatorProfile r y) :
      run (3/2-δ) (List.replicate b h) tent x ≤ 4294967296*Real.exp (nu*b) := by
    have ht (y : ℝ) : tent y ≤ operatorProfile r y := by
      by_cases hy : |y| ≤ 1
      · exact (max_le (sub_le_self _ (abs_nonneg _)) (by norm_num)).trans (profile_ge_one r hk hy)
      · have he : tent y = 0 := max_eq_right (sub_nonpos.mpr (le_of_not_ge hy))
        rw [he]
        exact operatorProfile_nonneg r y
    simpa only [one_mul] using run_tent_le_of_upper_test (a:=1) (B:=4294967296)
      (by norm_num) (Eventually.of_forall (fun y => by simpa only [one_mul] using ht y))
      (Eventually.of_forall hs) (Eventually.of_forall (profile_le_wordSize r)) b x
  exact ⟨hrun _ _ _ Favard.BalancedRows.positive144_checked (Favard.BalancedRows.actualUpper144 hδ),
    hrun _ _ _ Favard.BalancedRows.positive120_checked (Favard.BalancedRows.actualUpper120 hδ),
    hrun _ _ _ Favard.BalancedRows.positive72_checked (Favard.BalancedRows.actualUpper72 hδ)⟩

/-- Equation (6) for the three negative opposing laws, in either endpoint
zone wherever the flat lower test has been supplied. -/
theorem balanced_historyRU_negative_upper (P : List ℤ) (b : ℕ)
    {S : Set ℝ} {δ eta tau sigma : ℝ} {g : ℝ → ℝ}
    (hδ : δ ∈ Icc 0 (19/92160)) (hS : S ⊆ strip) (hU : 3/2-δ ∈ S)
    (hdiam : ∀ u ∈ S, ∀ v ∈ S, |u-v| ≤ 3/(128*(4:ℝ)^P.length))
    (hflat : FlatLowerTest (3/2-δ) eta tau sigma g) (heta : Real.exp eta/2 < 1)
    (hP : ∀ h ∈ P, 0 ≤ h ∧ h ≤ 192) (hD : 0 < historyDU P (3/2-δ)) :
    let C : ℝ := 4294967296*(1+8/balancedExtremeMin)/((1-Real.exp eta/2)*tau*sigma)
    (historyRU P (-144) b (3/2-δ) ≤ C*Real.exp ((29/100)*b)) ∧
    (historyRU P (-120) b (3/2-δ) ≤ C*Real.exp ((6/25)*b)) ∧
    (historyRU P (-72) b (3/2-δ) ≤ C*Real.exp ((3/20)*b)) := by
  have hp : ∀ h ∈ P, 0 ≤ h := fun h hh => (hP h hh).1
  have hmin : ∀ h ∈ P, balancedExtremeMin ≤ extremeWeight h :=
    fun h hh => balancedExtremeMin_le (by linarith [hp h hh]) (hP h hh).2
  have hrun (h : ℤ) (nu : ℝ) (hs : ∀ x,
      run (3/2-δ) (List.replicate b h) tent x ≤ 4294967296*Real.exp (nu*b)) :=
    historyRU_upper P b h (amin:=balancedExtremeMin) hS hU hdiam hflat heta
      balancedExtremeMin_pos hp hmin hD (by norm_num : (0:ℝ) ≤ 4294967296) hs
  exact ⟨hrun _ _ (fun x => (balanced_run_negative_upper hδ b x).1),
    hrun _ _ (fun x => (balanced_run_negative_upper hδ b x).2.1),
    hrun _ _ (fun x => (balanced_run_negative_upper hδ b x).2.2)⟩

theorem first_cell_activeMass_comparison (P : List ℤ) (b : ℕ) {δ : ℝ} {S : Set ℝ}
    (hS : S ⊆ strip) (hU : 3/2-δ ∈ S)
    (hdiam : ∀ u ∈ S, ∀ v ∈ S, |u-v| ≤ 3/(128*(4:ℝ)^P.length))
    (h₀ : 0 ≤ δ) (h₁ : δ ≤ 1/16777216) (hP : ∀ h ∈ P, 0 ≤ h ∧ h ≤ 192) :
    let eta : ℝ := 331/1000000
    let K : ℝ := 4*(1+8/balancedExtremeMin)/((1-Real.exp eta/2)*(1/(4:ℝ)^20)*(1/3))
    4*historyDU P (3/2-δ) ≤ activeMass S P ∧
      activeMass S P ≤ K*Real.exp (eta*b)*historyDU (P++List.replicate b 0) (3/2-δ) := by
  obtain ⟨g,hg⟩ := first_cell_flat_lower_test h₀ h₁
  exact activeMass_flat_comparison P b (amin:=balancedExtremeMin) hS hU hdiam hg first_eta_lt balancedExtremeMin_pos
    (fun h hh => (hP h hh).1)
    (fun h hh => balancedExtremeMin_le (by linarith [(hP h hh).1]) (hP h hh).2)

/-- A pointwise specialization of (6) through both flat operators on the
first cell. It includes the flat lower estimate used in the schedule. -/
theorem first_cell_flat_historyRU (P : List ℤ) (b : ℕ) {δ : ℝ}
    (h₀ : 0 ≤ δ) (h₁ : δ ≤ 1/16777216)
    (hP : ∀ h ∈ P, 0 ≤ h ∧ h ≤ 192) (hD : 0 < historyDU P (3/2-δ)) :
    let eta : ℝ := 331/1000000
    let A : ℝ := ((1-Real.exp eta/2)*(1/(4:ℝ)^20)*(1/3))/(1+8/balancedExtremeMin)
    A*Real.exp (-eta*b) ≤ historyRU P 0 b (3/2-δ) ∧
      historyRU P 0 b (3/2-δ) ≤ ((2:ℝ)^20/A)*Real.exp (eta*b) := by
  obtain ⟨g,hg⟩ := first_cell_flat_lower_test h₀ h₁
  let S : Set ℝ := {3/2-δ}
  have hS : S ⊆ strip := by
    rw [singleton_subset_iff]
    constructor <;> linarith only [h₀,h₁]
  have hdiam : ∀ u ∈ S, ∀ v ∈ S, |u-v| ≤ 3/(128*(4:ℝ)^P.length) := by
    intro u hu v hv
    rw [mem_singleton_iff.mp hu,mem_singleton_iff.mp hv,sub_self,abs_zero]
    positivity
  have hp : ∀ h ∈ P, 0 ≤ h := fun h hh => (hP h hh).1
  have hmin : ∀ h ∈ P, balancedExtremeMin ≤ extremeWeight h :=
    fun h hh => balancedExtremeMin_le (by linarith [hp h hh]) (hP h hh).2
  dsimp only
  refine ⟨historyRU_flat_lower P b (amin:=balancedExtremeMin) hS rfl hdiam hg first_eta_lt balancedExtremeMin_pos hp hmin hD, ?_⟩
  have h := historyRU_upper P b 0 (amin:=balancedExtremeMin) hS rfl hdiam hg first_eta_lt balancedExtremeMin_pos hp hmin hD
    (by positivity : (0:ℝ) ≤ 2^20) (first_cell_run_flat_upper h₀ h₁ b)
  refine h.trans_eq ?_
  rw [div_div_eq_mul_div]

/-- The first-cell comparison in the actual slope coordinate of the
archived lower induction, which supplies positivity of the denominator. -/
theorem first_cell_flat_historyR (P : List ℤ) (b : ℕ) {t : ℝ}
    (ht : 1/2 < t) (hu : t ≤ 1)
    (h₀ : 0 ≤ 3/2-normShift t) (h₁ : 3/2-normShift t ≤ 1/16777216)
    (hP : ∀ h ∈ P, 0 ≤ h ∧ h ≤ 192) :
    let eta : ℝ := 331/1000000
    let A : ℝ := ((1-Real.exp eta/2)*(1/(4:ℝ)^20)*(1/3))/(1+8/balancedExtremeMin)
    A*Real.exp (-eta*b) ≤ historyR P 0 b t ∧
      historyR P 0 b t ≤ ((2:ℝ)^20/A)*Real.exp (eta*b) := by
  have he : 3/2-(3/2-normShift t) = normShift t := by ring
  have hD : 0 < historyDU P (3/2-(3/2-normShift t)) := by
    rw [he,historyDU_normShift]
    exact historyD_pos P ht hu
  simpa only [he,historyRU_normShift] using first_cell_flat_historyRU P b h₀ h₁ hP hD

end Favard.TiltedPositiveAngular
