import Favard.BalancedHistoryMassPieces
import Mathlib.Algebra.Order.Field.GeomSum

/-! The uniform last-visit sum for the balanced endpoint. -/
noncomputable section
open Finset Set MeasureTheory Classical
namespace Favard.TiltedPositiveAngular
open Favard.BalancedSchedule

/-- The lower half of the flat spatial test, with explicit comparison constants. -/
structure FlatLowerTest (U eta tau sigma : ℝ) (g : ℝ → ℝ) : Prop where
  tau_pos : 0 < tau
  sigma_pos : 0 < sigma
  nonneg : 0 ≤ g
  triangle_ge : ∀ᵐ x ∂volume, tau*g x ≤ tent x
  subsolution : ∀ᵐ x ∂volume, Real.exp (-eta)*g x ≤ tiltTransfer U 0 g x
  interior : ∀ x ∈ Ioo (-7/8:ℝ) (7/8), sigma ≤ g x

private theorem prod_extreme (eta : ℝ) (P : List ℤ) :
    (P.map extremeWeight).prod =
      (P.map (flatLowerWeight eta)).prod * (Real.exp eta/2)^P.length := by
  induction P with
  | nil => simp
  | cons h P ih =>
    have he : extremeWeight h = flatLowerWeight eta h*(Real.exp eta/2) := by
      have hr := tilt_extreme_ratio eta h
      change extremeWeight h / flatLowerWeight eta h = _ at hr
      simpa only [mul_comm] using (div_eq_iff (flatLowerWeight_pos eta h).ne').mp hr
    simp only [List.map_cons,List.prod_cons,List.length_cons,he,ih,pow_succ]
    ring

private theorem prod_flat_zero (eta : ℝ) (b : ℕ) :
    ((List.replicate b (0:ℤ)).map (flatLowerWeight eta)).prod = Real.exp (-eta*b) := by
  have h : flatLowerWeight eta 0 = Real.exp (-eta) := by
    norm_num [flatLowerWeight,flatRatio,tiltZ_formula]
  simp only [List.map_replicate,List.prod_replicate,h,← Real.exp_nat_mul]
  congr 1
  ring

theorem geometric_reverse_le {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1) (m : ℕ) :
    (∑ j ∈ range (m+1), q^(m-j)) ≤ 1/(1-q) := by
  have href := sum_range_reflect (fun j => q^j) (m+1)
  simp only [add_tsub_cancel_right] at href
  rw [href]
  simpa [Nat.Ico_zero_eq_range] using geom_sum_Ico_le_of_lt_one (m:=0) (n:=m+1) hq hq'

/-- The contribution from last visits in the nonnegative prefix. The factor
from a following arbitrary list is its product of extreme weights. -/
theorem lastVisitSum_prefix_le (P Q : List ℤ) (b : ℕ)
    {U eta tau sigma amin : ℝ} {g : ℝ → ℝ}
    (hflat : FlatLowerTest U eta tau sigma g) (heta : Real.exp eta/2 < 1)
    (hamin : 0 < amin) (hP : ∀ h ∈ P, 0 ≤ h)
    (hmin : ∀ h ∈ P++Q, amin ≤ extremeWeight h) :
    (tau*sigma*Real.exp (-eta*b))*(∑ j ∈ range (P.length+1), lastVisitMass (P++Q) U j)
      ≤ ((1+8/amin)/(1-Real.exp eta/2)) *
        (4*historyDU (P++List.replicate b 0) U) * (Q.map extremeWeight).prod := by
  let q := Real.exp eta/2
  let B := 1+8/amin
  let A := (Q.map extremeWeight).prod
  let K := B*(4*historyDU (P++List.replicate b 0) U)*A
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hA : 0 ≤ A := by
    apply List.prod_nonneg
    intro x hx
    obtain ⟨h,_,rfl⟩ := List.mem_map.mp hx
    exact (extremeWeight_pos h).le
  have hK : 0 ≤ K := mul_nonneg (mul_nonneg hB (mul_nonneg (by norm_num) (historyDU_nonneg _ _))) hA
  have hm : 0 ≤ tau*sigma*Real.exp (-eta*b) := by positivity [hflat.tau_pos,hflat.sigma_pos]
  have hpoint (j : ℕ) (hj : j ∈ range (P.length+1)) :
      (tau*sigma*Real.exp (-eta*b))*lastVisitMass (P++Q) U j ≤ K*q^(P.length-j) := by
    have hj' : j ≤ P.length := by simpa using hj
    let T := P.take j
    let R := P.drop j
    let L := (R.map (flatLowerWeight eta)).prod
    have hlength : T.length = j := List.length_take_of_le hj'
    have happ : T++R = P := List.take_append_drop j P
    have hevent : lastVisitMass (P++Q) U j = interiorMass T U *
        wordSum (R++Q) (fun e => if extremalTail (e.drop 1) then 1 else 0) := by
      rw [← hlength, ← happ, List.append_assoc, lastVisitMass_append]
    have htail := oneFreeTailMass_le (R++Q) hamin (fun h hh => by
      apply hmin h
      rw [← happ,List.append_assoc]
      exact List.mem_append_right _ hh)
    rw [List.map_append,List.prod_append,prod_extreme eta R,List.length_drop] at htail
    have htemp := interiorMass_lower_run T (R++List.replicate b 0)
      hflat.tau_pos.le hflat.nonneg hflat.triangle_ge hflat.subsolution hflat.interior
      (fun h hh => by
        rcases List.mem_append.mp hh with hh | hh
        · exact hP h (List.mem_of_mem_drop hh)
        · rw [(List.eq_of_mem_replicate hh : h = 0)])
    rw [List.map_append,List.prod_append,prod_flat_zero,← List.append_assoc,happ] at htemp
    calc
      _ ≤ (tau*sigma*Real.exp (-eta*b))*(interiorMass T U*(B*(L*q^(P.length-j)*A))) := by
        rw [hevent]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left htail (interiorMass_nonneg T U)) hm
      _ = ((tau*(L*Real.exp (-eta*b)))*sigma*interiorMass T U)*(B*A*q^(P.length-j)) := by ring
      _ ≤ _ := by
        dsimp [K]
        simpa only [mul_assoc,mul_left_comm,mul_comm] using
          mul_le_mul_of_nonneg_right htemp (by positivity : 0 ≤ B*A*q^(P.length-j))
  rw [mul_sum]
  calc
    _ ≤ ∑ j ∈ range (P.length+1), K*q^(P.length-j) := sum_le_sum hpoint
    _ = K*∑ j ∈ range (P.length+1), q^(P.length-j) := by rw [mul_sum]
    _ ≤ _ := by
      calc
        _ ≤ K*(1/(1-q)) := mul_le_mul_of_nonneg_left (geometric_reverse_le hq heta _) hK
        _ = _ := by dsimp [K,B,q,A]; ring

/-- The two-sided active-mass estimate (5). -/
theorem activeMass_flat_comparison (P : List ℤ) (b : ℕ)
    {S : Set ℝ} {U eta tau sigma amin : ℝ} {g : ℝ → ℝ}
    (hS : S ⊆ strip) (hU : U ∈ S)
    (hdiam : ∀ u ∈ S, ∀ v ∈ S, |u-v| ≤ 3/(128*(4:ℝ)^P.length))
    (hflat : FlatLowerTest U eta tau sigma g) (heta : Real.exp eta/2 < 1)
    (hamin : 0 < amin) (hP : ∀ h ∈ P, 0 ≤ h) (hmin : ∀ h ∈ P, amin ≤ extremeWeight h) :
    4*historyDU P U ≤ activeMass S P ∧
    activeMass S P ≤ (4*(1+8/amin)/((1-Real.exp eta/2)*tau*sigma)) *
      Real.exp (eta*b)*historyDU (P++List.replicate b 0) U := by
  refine ⟨four_historyDU_le_activeMass P hU,?_⟩
  have hm : 0 < tau*sigma*Real.exp (-eta*b) := by positivity [hflat.tau_pos,hflat.sigma_pos]
  have hs := lastVisitSum_prefix_le P [] b hflat heta hamin hP (by simpa using hmin)
  simp only [List.append_nil,List.map_nil,List.prod_nil,mul_one] at hs
  have ht := (mul_le_mul_of_nonneg_left (activeMass_le_lastVisitSum P hS hU hdiam)
    hm.le).trans hs
  refine (le_div_iff₀' hm).mpr ht |>.trans_eq ?_
  rw [show -eta*(b:ℝ) = -(eta*b) by ring,Real.exp_neg]
  have hp := (Real.exp_pos (eta*b)).ne'
  field_simp [hp,(sub_pos.mpr heta).ne',hflat.tau_pos.ne',hflat.sigma_pos.ne']

/-- The lower run comparison in (6), for the actual balanced ratio. -/
theorem historyRU_flat_lower (P : List ℤ) (b : ℕ) {S : Set ℝ}
    {U eta tau sigma amin : ℝ} {g : ℝ → ℝ}
    (hS : S ⊆ strip) (hU : U ∈ S)
    (hdiam : ∀ u ∈ S, ∀ v ∈ S, |u-v| ≤ 3/(128*(4:ℝ)^P.length))
    (hflat : FlatLowerTest U eta tau sigma g) (heta : Real.exp eta/2 < 1)
    (hamin : 0 < amin) (hP : ∀ h ∈ P, 0 ≤ h) (hmin : ∀ h ∈ P, amin ≤ extremeWeight h)
    (hD : 0 < historyDU P U) :
    ((1-Real.exp eta/2)*tau*sigma/(1+8/amin))*Real.exp (-eta*b) ≤ historyRU P 0 b U := by
  obtain ⟨hl,hu⟩ := activeMass_flat_comparison P b hS hU hdiam hflat heta hamin hP hmin
  have hden : 0 < (1-Real.exp eta/2)*tau*sigma :=
    mul_pos (mul_pos (sub_pos.mpr heta) hflat.tau_pos) hflat.sigma_pos
  have hB : 0 < 1+8/amin := by positivity
  have hk : 0 < (4*(1+8/amin)/((1-Real.exp eta/2)*tau*sigma))*Real.exp (eta*b) := by positivity
  have hh := (div_le_iff₀' hk).mpr (hl.trans hu)
  apply (le_div_iff₀ hD).mpr
  apply le_trans _ hh
  apply le_of_eq
  rw [show -eta*(b:ℝ) = -(eta*b) by ring,Real.exp_neg]
  field_simp [hden.ne',hB.ne',(Real.exp_pos (eta*b)).ne',hflat.tau_pos.ne',
    hflat.sigma_pos.ne',(sub_pos.mpr heta).ne']

end Favard.TiltedPositiveAngular
