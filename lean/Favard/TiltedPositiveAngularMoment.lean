import Favard.TiltedPositiveAngularGrowth

/-! The normalized-history angular moment on an equal-width bin. -/

noncomputable section
open MeasureTheory Set Finset
namespace Favard.TiltedPositiveAngular
open Favard.BalancedSchedule

theorem historyDU_pos (P : List ℤ) {U : ℝ} (hU : U ∈ strip) : 0 < historyDU P U := by
  let t := U/(3-U)
  have hd : 0 < 3-U := by linarith only [hU.2]
  have ht : 1/2 < t := (lt_div_iff₀ hd).mpr (by linarith only [hU.1])
  have ht' : t ≤ 1 := (div_le_iff₀ hd).mpr (by linarith only [hU.2])
  have he : normShift t = U := by
    unfold normShift t
    field_simp [hd.ne']
    ring
  rw [← he, historyDU_normShift]
  exact historyD_pos P ht ht'

theorem historyDU_continuous (P : List ℤ) : Continuous (historyDU P) := by
  unfold historyDU
  apply Continuous.const_mul
  simp_rw [← wordSum_follow]
  unfold wordSum
  apply continuous_finsetSum
  intro d _
  apply Continuous.const_mul
  obtain ⟨a,b,_,he⟩ := state_affine (digits P d)
  change Continuous (fun u => tent (state (digits P d) u))
  simp_rw [he]
  unfold tent
  fun_prop

theorem historyRU_continuousOn (P : List ℤ) (h : ℤ) (b : ℕ) :
    ContinuousOn (historyRU P h b) strip :=
  (historyDU_continuous _).continuousOn.div (historyDU_continuous _).continuousOn
    (fun _ hu => (historyDU_pos P hu).ne')

theorem historyRU_moment_on_bin (h : ℤ) {r : ℕ} (hr : 0 < r) {C ρ c₀ : ℝ}
    (hm : SpatialMoment h r C ρ) (hC : 0 ≤ C) (hρ : 0 ≤ ρ) (hc₀ : 0 < c₀) :
    ∃ N : ℕ, ∀ (a c : ℝ) (P : List ℤ) (b : ℕ) (K : ℝ),
      0 < P.length → c₀ ≤ c → c ≤ 1/2 → meshBin a c P.length 0 ⊆ strip → 0 ≤ K →
      (∀ u ∈ meshBin a c P.length 0,
        activeMass (meshBin a c P.length 0) P ≤ K*(4*historyDU P u)) →
      IntegrableOn (fun u => (historyRU P h b u)^r) (meshBin a c P.length 0) ∧
      (∫ u in meshBin a c P.length 0, (historyRU P h b u)^r) ≤
        volume.real (meshBin a c P.length 0) * K^r * ((b:ℝ)+1)^N * ρ^b := by
  obtain ⟨N,hN⟩ := gridMoment_growth h hr hm hC hρ hc₀
  refine ⟨N,?_⟩
  intro a c P b K hP hc hc' hstrip hK hnorm
  let B := meshBin a c P.length 0
  let S (i : Fin (4^b)) := meshBin a c (P.length+b) i
  let M := activeMass B P
  let Q := P++List.replicate b h
  let F (u : ℝ) := (historyRU P h b u)^r
  let w := meshWidth c P.length
  have hcp := hc₀.trans_le hc
  have hw : 0 < w := meshWidth_pos hcp P.length
  have hB : B = Ioc a (a+w) := by simp [B, w, meshBin]
  have hBclosed : Icc a (a+w) ⊆ strip := by
    rw [← closure_Ioc (by linarith only [hw]), ← hB]
    exact closure_minimal hstrip isClosed_Icc
  have hI : IntegrableOn F B := by
    rw [hB]
    exact ((((historyRU_continuousOn P h b).mono hBclosed).pow r).intervalIntegrable_of_Icc
      (by linarith only [hw])).1
  have hM : 0 < M := by
    have hu : a+w ∈ B := by rw [hB]; exact ⟨by linarith only [hw],le_rfl⟩
    exact (mul_pos (by norm_num) (historyDU_pos P (hstrip hu))).trans_le
      (four_historyDU_le_activeMass P hu)
  have hsub (i : Fin (4^b)) : S i ⊆ B := by
    simpa only [S,B,zero_mul,zero_add] using meshBin_child_subset (a := a) hcp P.length b 0 i
  have hdisj : Pairwise (fun i j => Disjoint (S i) (S j)) := by
    intro i j hij
    exact meshBin_disjoint (a := a) hcp (P.length+b) (fun he => hij (Fin.ext he))
  have hcover : (⋃ i, S i) = B := by
    simpa only [S,B,zero_mul,zero_add] using meshBin_children (a := a) hcp P.length b 0
  have hpoint (i : Fin (4^b)) (u : ℝ) (hu : u ∈ S i) :
      F u ≤ (K/M)^r * (activeMass (S i) Q)^r := by
    rw [← mul_pow]
    apply pow_le_pow_left₀ (historyRU_nonneg P h b u)
    have hp := historyDU_pos P (hstrip (hsub i hu))
    change historyDU Q u / historyDU P u ≤ K/M * activeMass (S i) Q
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hp hM]
    have hleft := mul_le_mul_of_nonneg_right (four_historyDU_le_activeMass Q hu) hM.le
    have hright := mul_le_mul_of_nonneg_left (hnorm u (hsub i hu)) (activeMass_nonneg (S i) Q)
    nlinarith only [hleft,hright]
  refine ⟨hI,?_⟩
  calc
    _ = ∑ i, ∫ u in S i, F u := by
      change (∫ u in B, F u) = _
      rw [← hcover]
      exact integral_iUnion_fintype (s := S) (fun _ => measurableSet_Ioc) hdisj
        (fun i => hI.mono_set (hsub i))
    _ ≤ ∑ i, (K/M)^r * (volume.real (S i) * (activeMass (S i) Q)^r) := by
      apply sum_le_sum
      intro i _
      have hfin : volume (S i) ≠ ⊤ :=
        ((measure_mono ((hsub i).trans hstrip)).trans_lt isCompact_Icc.measure_lt_top).ne
      have hi := setIntegral_mono_on (hI.mono_set (hsub i)) (integrableOn_const hfin)
        (measurableSet_Ioc : MeasurableSet (S i)) (hpoint i)
      refine hi.trans_eq ?_
      rw [setIntegral_const, smul_eq_mul]
      ring
    _ = (K/M)^r * gridMoment a c P h b r := by rw [gridMoment,mul_sum]
    _ ≤ (K/M)^r * (((b:ℝ)+1)^N * ρ^b * gridMoment a c P h 0 r) :=
      mul_le_mul_of_nonneg_left (hN a c P b hP hc hc' hstrip) (by positivity)
    _ = _ := by
      rw [gridMoment_zero, div_pow]
      change K^r/M^r * (((b:ℝ)+1)^N * ρ^b * (volume.real B*M^r)) = _
      field_simp [hM.ne']
      ring

end Favard.TiltedPositiveAngular

#print axioms Favard.TiltedPositiveAngular.historyRU_moment_on_bin
