import Favard.BalancedHistoryRunUpper

/-! The active mass after appending a constant negative-law block. -/
noncomputable section
open Set Finset Classical
namespace Favard.TiltedPositiveAngular
open Favard.BalancedSchedule

/-- The reblocked active-mass bound following (6), under the tested upper
run bound for the appended law. -/
theorem activeMass_reblocked_le (P : List ℤ) (v : ℕ) (h : ℤ)
    {S : Set ℝ} {U eta tau sigma amin C nu : ℝ} {g : ℝ → ℝ}
    (hS : S ⊆ strip) (hU : U ∈ S)
    (hdiam : ∀ u ∈ S, ∀ w ∈ S, |u-w| ≤ 3/(128*(4:ℝ)^(P.length+v)))
    (hflat : FlatLowerTest U eta tau sigma g) (heta : Real.exp eta/2 < 1)
    (hamin : 0 < amin) (hP : ∀ i ∈ P, 0 ≤ i)
    (hmin : ∀ i ∈ P, amin ≤ extremeWeight i)
    (hmin' : amin ≤ extremeWeight h) (hh : -192 ≤ h)
    (hC : 0 ≤ C) (hnu : 0 ≤ nu)
    (hUpper : ∀ j ≤ v, historyDU (P++List.replicate j h) U ≤
      C*Real.exp (nu*j)*historyDU P U) :
    let B := 1+8/amin
    let K := (4*B/((1-Real.exp eta/2)*tau*sigma)) +
      ((64/3)*B*C/(1-extremeWeight h))
    activeMass S (P++List.replicate v h) ≤ K*Real.exp (nu*v)*historyDU P U := by
  let B := 1+8/amin
  let Q := P++List.replicate v h
  let a := extremeWeight h
  let E := Real.exp (nu*v)*historyDU P U
  let K₀ := 4*B/((1-Real.exp eta/2)*tau*sigma)
  let K₁ := (64/3)*B*C/(1-a)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have ha : 0 ≤ a := (extremeWeight_pos h).le
  have ha' : a < 1 := tilt_extreme_lt_one hh
  have hE : 0 ≤ E := mul_nonneg (Real.exp_pos _).le (historyDU_nonneg _ _)
  have hK : 0 ≤ K₀ := by
    apply div_nonneg (mul_nonneg (by norm_num) hB)
    exact mul_nonneg (mul_nonneg (sub_nonneg.mpr heta.le) hflat.tau_pos.le) hflat.sigma_pos.le
  have hEarly : (∑ j ∈ range (P.length+1), lastVisitMass Q U j) ≤ K₀*E := by
    have he := lastVisitSum_prefix_le P (List.replicate v h) 0 hflat heta hamin hP
      (fun i hi => by
        rcases List.mem_append.mp hi with hi | hi
        · exact hmin i hi
        · rw [(List.eq_of_mem_replicate hi : i = h)]
          exact hmin')
    simp only [Nat.cast_zero,mul_zero,Real.exp_zero,mul_one,List.replicate_zero,List.append_nil,
      List.map_replicate,List.prod_replicate] at he
    have hd := (le_div_iff₀' (mul_pos hflat.tau_pos hflat.sigma_pos)).mpr he
    apply hd.trans
    calc
      _ = K₀*(historyDU P U*a^v) := by
        dsimp [K₀,B,a]
        field_simp [(sub_pos.mpr heta).ne',hflat.tau_pos.ne',hflat.sigma_pos.ne']
      _ ≤ K₀*E := by
        apply mul_le_mul_of_nonneg_left _ hK
        rw [mul_comm (historyDU P U) (a^v)]
        exact mul_le_mul_of_nonneg_right
          ((pow_le_one₀ ha ha'.le).trans (Real.one_le_exp (mul_nonneg hnu (by positivity))))
          (historyDU_nonneg P U)
  have hLate : (∑ j ∈ range v, lastVisitMass Q U (P.length+1+j)) ≤ K₁*E := by
    cases v with
    | zero =>
      rw [sum_range_zero]
      exact mul_nonneg (div_nonneg (by positivity) (sub_nonneg.mpr ha'.le)) hE
    | succ v =>
      have hp (j : ℕ) (hj : j ∈ range (v+1)) :
          lastVisitMass (P++List.replicate (v+1) h) U (P.length+1+j) ≤
            (64/3)*B*C*E*a^(v-j) := by
        have hj' : j ≤ v := by simpa using hj
        let T := P++List.replicate (j+1) h
        let R := List.replicate (v-j) h
        have hsplit : T++R = P++List.replicate (v+1) h := by
          dsimp [T,R]
          rw [List.append_assoc,← List.replicate_add,show j+1+(v-j)=v+1 by omega]
        have hlength : T.length = P.length+1+j := by simp [T]; omega
        have ht : lastVisitMass (P++List.replicate (v+1) h) U (P.length+1+j) =
            interiorMass T U * wordSum R (fun d => if extremalTail (d.drop 1) then 1 else 0) := by
          rw [← hsplit,← hlength,lastVisitMass_append]
        have hf := oneFreeTailMass_le R hamin (fun i hi => by
          rw [(List.eq_of_mem_replicate hi : i = h)]
          exact hmin')
        have hf' : wordSum R (fun d => if extremalTail (d.drop 1) then 1 else 0) ≤ B*a^(v-j) := by
          simpa only [R,List.map_replicate,List.prod_replicate] using hf
        have hUpper' : historyDU T U ≤ C*E := by
          refine (hUpper (j+1) (by omega)).trans ?_
          dsimp only [E]
          rw [← mul_assoc C]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
              (Nat.cast_le.mpr (show j+1 ≤ v+1 by omega)) hnu)) hC) (historyDU_nonneg _ _)
        rw [ht]
        calc
          _ ≤ interiorMass T U*(B*a^(v-j)) := mul_le_mul_of_nonneg_left hf' (interiorMass_nonneg _ _)
          _ ≤ ((64/3)*(C*E))*(B*a^(v-j)) := by
            apply mul_le_mul_of_nonneg_right _ (mul_nonneg hB (pow_nonneg ha _))
            exact (interiorMass_le_historyDU T U).trans
              (mul_le_mul_of_nonneg_left hUpper' (by norm_num))
          _ = _ := by ring
      calc
        _ ≤ ∑ j ∈ range (v+1), (64/3)*B*C*E*a^(v-j) := sum_le_sum hp
        _ = ((64/3)*B*C*E)*∑ j ∈ range (v+1), a^(v-j) := by rw [mul_sum]
        _ ≤ ((64/3)*B*C*E)*(1/(1-a)) := mul_le_mul_of_nonneg_left
          (geometric_reverse_le ha ha' v) (by positivity)
        _ = _ := by dsimp [K₁]; ring
  have ht := activeMass_le_lastVisitSum Q hS hU (by simpa [Q] using hdiam)
  change _ ≤ (K₀+K₁)*Real.exp (nu*v)*historyDU P U
  refine ht.trans ?_
  have hlen : Q.length+1 = (P.length+1)+v := by simp [Q]; omega
  rw [hlen,sum_range_add]
  exact (add_le_add hEarly hLate).trans_eq (by dsimp [E]; ring)

end Favard.TiltedPositiveAngular
