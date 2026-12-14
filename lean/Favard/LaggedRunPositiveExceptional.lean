import Favard.LaggedRunPositiveRatio
import Mathlib.MeasureTheory.Measure.Real

/-! The angular sum of the bin ratio majorants bounds the exceptional measure. -/
noncomputable section
open MeasureTheory Set Finset
namespace Favard

abbrev laggedFirstGapVolume : Measure ℝ := volume.restrict (Ioc laggedFirstGapLeft laggedFirstGapRight)

instance laggedFirstGapVolume_finite : IsFiniteMeasure laggedFirstGapVolume where
  measure_univ_lt_top := by
    rw [Measure.restrict_apply MeasurableSet.univ,univ_inter]
    exact isCompact_Icc.measure_lt_top.trans_le' (measure_mono Ioc_subset_Icc_self)

theorem laggedAngularCoordinate_sub_bound {t u : ℝ}
    (ht : t ∈ Icc laggedFirstGapLeft laggedFirstGapRight)
    (hu : u ∈ Icc laggedFirstGapLeft laggedFirstGapRight) :
    |t-u| ≤ 7*|laggedAngularCoordinate t-laggedAngularCoordinate u| := by
  have ht₀ : 0 < 1+4*t := by linarith only [ht.1, show 0 ≤ laggedFirstGapLeft by norm_num]
  have hu₀ : 0 < 1+4*u := by linarith only [hu.1, show 0 ≤ laggedFirstGapLeft by norm_num]
  have ht₁ : 1+4*t ≤ 5 := by linarith only [ht.2, show laggedFirstGapRight ≤ 1 by norm_num]
  have hu₁ : 1+4*u ≤ 5 := by linarith only [hu.2, show laggedFirstGapRight ≤ 1 by norm_num]
  have he : t-u = -((1+4*t)*(1+4*u)/4)*(laggedAngularCoordinate t-laggedAngularCoordinate u) := by
    unfold laggedAngularCoordinate laggedU
    have ht' : 1+t*4 ≠ 0 := by linarith only [ht₀]
    have hu' : 1+u*4 ≠ 0 := by linarith only [hu₀]
    field_simp [ht₀.ne',hu₀.ne',ht',hu'] <;> ring
  conv_lhs => rw [he]
  rw [abs_mul,abs_neg,abs_of_nonneg (by positivity : 0 ≤ (1+4*t)*(1+4*u)/4)]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  linarith only [mul_le_mul ht₁ hu₁ hu₀.le (by norm_num : 0 ≤ (5:ℝ))]

private theorem laggedMeshBin_t_volume {a c : ℝ} (hc : 0 < c) (m i : ℕ) :
    laggedFirstGapVolume.real (laggedAngularCoordinate ⁻¹' laggedMeshBin a c m i) ≤
      14*volume.real (laggedMeshBin a c m i) := by
  let J := Ioc laggedFirstGapLeft laggedFirstGapRight
  let S := (laggedAngularCoordinate ⁻¹' laggedMeshBin a c m i) ∩ J
  change (volume.restrict J).real _ ≤ _
  rw [measureReal_restrict_apply' measurableSet_Ioc]
  change volume.real S ≤ _
  rw [laggedMeshBin_volume hc]
  by_cases hS : S.Nonempty
  · obtain ⟨u,hu⟩ := hS
    let ℓ := 7*laggedMeshWidth c m
    have hS' : S ⊆ Icc (u-ℓ) (u+ℓ) := by
      intro t ht
      have hD := laggedMeshBin_diameter hc m i _ ht.1 _ hu.1
      have hL := (laggedAngularCoordinate_sub_bound (Ioc_subset_Icc_self ht.2)
        (Ioc_subset_Icc_self hu.2)).trans (mul_le_mul_of_nonneg_left hD (by norm_num))
      obtain ⟨hl,hr⟩ := abs_le.mp hL
      exact ⟨by dsimp [ℓ]; linarith only [hl], by dsimp [ℓ]; linarith only [hr]⟩
    refine (measureReal_mono hS' isCompact_Icc.measure_lt_top.ne).trans_eq ?_
    rw [measureReal_def,Real.volume_Icc,show u+ℓ-(u-ℓ)=14*laggedMeshWidth c m by dsimp [ℓ]; ring]
    exact ENNReal.toReal_ofReal (mul_nonneg (by norm_num) (laggedMeshWidth_pos hc m).le)
  · rw [not_nonempty_iff_eq_empty.mp hS]
    simpa only [measureReal_empty] using mul_nonneg (by norm_num : 0 ≤ (14:ℝ)) (laggedMeshWidth_pos hc m).le

abbrev laggedRatioBad (P : List ℝ) (h : ℝ) (b : ℕ) (T : ℝ) (B : Set ℝ) : Set ℝ :=
  {t ∈ Ioc laggedFirstGapLeft laggedFirstGapRight |
    laggedAngularCoordinate t ∈ B ∧ T < laggedRunR P h b t}

theorem laggedRatioBad_measure_on_parent {a c h T D ρ : ℝ} {d r : ℕ}
    (hc : 0 < c) (hc' : c ≤ 1/2048) (hT : 0 < T)
    (P : List ℝ) (hP : ∀ h ∈ P, 0 ≤ h ∧ h ≤ 192) (b : ℕ)
    (hstrip : laggedMeshBin a c P.length 0 ⊆ laggedAngularWalls)
    (hMoment : (∑ i : Fin (4^b), volume.real (laggedMeshBin a c (P.length+b) i) *
          (laggedRatioBinValue a c P h b i)^r) ≤
          D*((b:ℝ)+1)^d*ρ^b*volume.real (laggedMeshBin a c P.length 0)) :
    laggedFirstGapVolume.real (laggedRatioBad P h b T (laggedMeshBin a c P.length 0)) ≤
      (14*D*((b:ℝ)+1)^d*ρ^b/T^r)*volume.real (laggedMeshBin a c P.length 0) := by
  classical
  let S : Finset (Fin (4^b)) := univ.filter (fun i => T < laggedRatioBinValue a c P h b i)
  let B (i : Fin (4^b)) := laggedMeshBin a c (P.length+b) i
  have hsub : laggedRatioBad P h b T (laggedMeshBin a c P.length 0) ⊆
      ⋃ i ∈ S, laggedAngularCoordinate ⁻¹' B i := by
    intro t ht
    have hz := ht.2.1
    rw [← laggedMeshBin_children hc P.length b 0] at hz
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz
    have hz' : laggedAngularCoordinate t ∈ B i := by simpa only [zero_mul,zero_add,B] using hi
    apply mem_iUnion₂.mpr
    refine ⟨i,mem_filter.mpr ⟨mem_univ i, ?_⟩,hz'⟩
    exact ht.2.2.trans_le (laggedRunR_le_binValue hc hc' P hP h b i hstrip (Ioc_subset_Icc_self ht.1) hz')
  have hweights : (∑ i ∈ S, volume.real (B i)) ≤
      (∑ i : Fin (4^b), volume.real (B i) * (laggedRatioBinValue a c P h b i)^r)/T^r := by
    apply (le_div_iff₀ (pow_pos hT _)).mpr
    rw [sum_mul]
    exact (sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hT.le (le_of_lt (mem_filter.mp hi).2) r) ENNReal.toReal_nonneg).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ =>
        mul_nonneg ENNReal.toReal_nonneg (pow_nonneg (laggedRatioBinValue_nonneg a c P h b i) _))
  calc
    _ ≤ ∑ i ∈ S, laggedFirstGapVolume.real (laggedAngularCoordinate ⁻¹' B i) :=
      (measureReal_mono hsub (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le S _)
    _ ≤ 14*(∑ i ∈ S, volume.real (B i)) := by
      rw [mul_sum]
      exact sum_le_sum fun i _ => laggedMeshBin_t_volume hc _ _
    _ ≤ 14*((D*((b:ℝ)+1)^d*ρ^b*volume.real (laggedMeshBin a c P.length 0))/T^r) :=
      mul_le_mul_of_nonneg_left (hweights.trans (div_le_div_of_nonneg_right hMoment (pow_nonneg hT.le _))) (by norm_num)
    _ = _ := by ring

end Favard
