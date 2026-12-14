import Favard.LaggedRunPositiveExceptional

/-! Positive ratio estimates over unions of early-history bins. -/
noncomputable section
open MeasureTheory Set Finset
namespace Favard

/-- A level-j bin can be subdivided to the length of the prefix with total volume unchanged. -/
theorem laggedRatioBad_measure_on_coarse {a c h T D ρ : ℝ} {d r : ℕ}
    (hc : 0 < c) (hc' : c ≤ 1/2048) (hD : 0 ≤ D) (hρ : 0 ≤ ρ) (hT : 0 < T)
    (P : List ℝ) (hP : ∀ h ∈ P, 0 ≤ h ∧ h ≤ 192) (b j : ℕ) (hj : j ≤ P.length)
    (hstrip : laggedMeshBin a c j 0 ⊆ laggedAngularWalls)
    (hMoment : ∀ x, laggedMeshBin x c P.length 0 ⊆ laggedAngularWalls →
      (∑ i : Fin (4^b), volume.real (laggedMeshBin x c (P.length+b) i) *
        (laggedRatioBinValue x c P h b i)^r) ≤
          D*((b:ℝ)+1)^d*ρ^b*volume.real (laggedMeshBin x c P.length 0)) :
    laggedFirstGapVolume.real (laggedRatioBad P h b T (laggedMeshBin a c j 0)) ≤
      (14*D*((b:ℝ)+1)^d*ρ^b/T^r)*volume.real (laggedMeshBin a c j 0) := by
  let k := P.length-j
  have hk : j+k = P.length := Nat.add_sub_of_le hj
  let B (i : Fin (4^k)) := laggedMeshBin a c P.length i
  have hB (i : Fin (4^k)) : B i ⊆ laggedMeshBin a c j 0 := by
    simpa only [hk, B, zero_mul, zero_add] using laggedMeshBin_child_subset (a := a) hc j k 0 i
  have hcover : (⋃ i, B i) = laggedMeshBin a c j 0 := by
    simpa only [hk, B, zero_mul, zero_add] using laggedMeshBin_children (a := a) hc j k 0
  have hsub : laggedRatioBad P h b T (laggedMeshBin a c j 0) ⊆ ⋃ i, laggedRatioBad P h b T (B i) := by
    intro t ht
    have hz := ht.2.1
    rw [← hcover] at hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz
    exact mem_iUnion.mpr ⟨i,ht.1,hi,ht.2.2⟩
  let W := 14*D*((b:ℝ)+1)^d*ρ^b/T^r
  have hlocal (i : Fin (4^k)) : laggedFirstGapVolume.real (laggedRatioBad P h b T (B i)) ≤ W*volume.real (B i) := by
    let x := a+(i:ℝ)*laggedMeshWidth c P.length
    have he : B i = laggedMeshBin x c P.length 0 := by
      unfold B x laggedMeshBin
      simp only [Nat.cast_zero,zero_mul,add_zero,zero_add]
      congr 1
      ring
    rw [he]
    exact laggedRatioBad_measure_on_parent hc hc' hT P hP b
      (he ▸ (hB i).trans hstrip) (hMoment x (he ▸ (hB i).trans hstrip))
  calc
    _ ≤ ∑ i, laggedFirstGapVolume.real (laggedRatioBad P h b T (B i)) :=
      (measureReal_mono hsub (measure_ne_top _ _)).trans (measureReal_iUnion_fintype_le _)
    _ ≤ ∑ i, W*volume.real (B i) := sum_le_sum fun i _ => hlocal i
    _ = W*volume.real (laggedMeshBin a c j 0) := by
      rw [← mul_sum]
      congr 1
      simp only [B,laggedMeshBin_volume hc,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
      rw [← hk,laggedMeshWidth_mul_pow]

/-- Return to a standard level-j mesh bin before summing, using only that the union covers the event. -/
theorem laggedRatioBad_measure_on_cover {ι : Type*} (S : Finset ι) (a : ι → ℝ)
    {c h T D ρ : ℝ} {d r : ℕ} (hc : 0 < c) (hc' : c ≤ 1/2048) (hD : 0 ≤ D) (hρ : 0 ≤ ρ) (hT : 0 < T)
    (P : List ℝ) (hP : ∀ h ∈ P, 0 ≤ h ∧ h ≤ 192) (b j : ℕ) (hj : j ≤ P.length)
    (hstrip : ∀ i ∈ S, laggedMeshBin (a i) c j 0 ⊆ laggedAngularWalls)
    (hMoment : ∀ x, laggedMeshBin x c P.length 0 ⊆ laggedAngularWalls →
      (∑ i : Fin (4^b), volume.real (laggedMeshBin x c (P.length+b) i) *
        (laggedRatioBinValue x c P h b i)^r) ≤
          D*((b:ℝ)+1)^d*ρ^b*volume.real (laggedMeshBin x c P.length 0)) :
    laggedFirstGapVolume.real (laggedRatioBad P h b T (⋃ i ∈ S, laggedMeshBin (a i) c j 0)) ≤
      (14*D*((b:ℝ)+1)^d*ρ^b/T^r)*∑ i ∈ S, volume.real (laggedMeshBin (a i) c j 0) := by
  let B (i : ι) := laggedMeshBin (a i) c j 0
  have hsub : laggedRatioBad P h b T (⋃ i ∈ S, B i) ⊆ ⋃ i ∈ S, laggedRatioBad P h b T (B i) := by
    intro t ht
    obtain ⟨i,hi,hz⟩ := mem_iUnion₂.mp ht.2.1
    exact mem_iUnion₂.mpr ⟨i,hi,ht.1,hz,ht.2.2⟩
  refine ((measureReal_mono hsub (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le S _)).trans ?_
  rw [mul_sum]
  exact sum_le_sum fun i hi => laggedRatioBad_measure_on_coarse hc hc' hD hρ hT P hP b j hj (hstrip i hi) hMoment

/-- Choosing the Markov threshold cancels the spatial rate and the early-history loss exactly. -/
theorem laggedRatioThreshold_pow {s w ρ : ℝ} {b r : ℕ} (hr : 0 < r) (hρ : 0 < ρ) :
    (Real.exp (((1-s)/(r:ℝ))*w+(Real.log ρ/(r:ℝ))*b))^r = Real.exp ((1-s)*w)*ρ^b := by
  rw [← Real.exp_nat_mul,show (r:ℝ)*((1-s)/(r:ℝ)*w+Real.log ρ/(r:ℝ)*b) =
    (1-s)*w+(b:ℝ)*Real.log ρ by field_simp [Nat.cast_ne_zero.mpr hr.ne']]
  rw [Real.exp_add,Real.exp_nat_mul,Real.exp_log hρ]

end Favard
