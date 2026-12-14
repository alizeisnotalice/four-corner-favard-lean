import Favard.SupportStep

/-! Interval mass of descendant supports from the perturbed prefix grid. -/
noncomputable section
open Set MeasureTheory Filter
namespace Favard

def depthSupport (n : ℕ) (t : ℝ) := {x : ℝ | 0 < Z n t x}

theorem depthSupport_length (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    volume.real (depthSupport n t) = hit t n := volume_Z_pos n ht

theorem depthSupport_measurable (n : ℕ) (t : ℝ) : MeasurableSet (depthSupport n t) :=
  measurableSet_lt measurable_const (measurable_supportZ _ _)

theorem depthSupport_lt_top (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    volume (depthSupport n t) < ⊤ := lt_of_le_of_lt (measure_mono (Z_pos_subset _ ht)) measure_Icc_lt_top

theorem prefixStart_grid_error {t : ℝ} (ht : 1/2 ≤ t) (k i : ℕ) (hi : i < 4^k) :
    |prefixStart k i t - (i:ℝ) / (4:ℝ)^k| ≤ tilt t := by
  have ht' : 0 ≤ t := by linarith
  have hp : 0 ≤ tilt t := div_nonneg (sub_nonneg.mpr ht) (by linarith)
  rw [prefixStart_eq_tileStart k i hi ht',tileStart]
  push_cast
  rw [add_sub_cancel_left,abs_mul,abs_of_nonneg hp]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right ((hasTiles_prefixCoeff k).1 i hi) hp

private theorem grid_card {W : Finset ℕ} {d L U : ℝ} (hd : 0 < d) (hLU : L ≤ U)
    (hw : ∀ i ∈ W, L ≤ i*d ∧ i*d ≤ U) : W.card * d ≤ (U-L)+d := by
  classical
  by_cases h : W.Nonempty
  · let i := W.min' h
    let j := W.max' h
    have hi : i ∈ W := Finset.min'_mem _ _
    have hj : j ∈ W := Finset.max'_mem _ _
    have hij : i ≤ j := Finset.min'_le _ _ hj
    have hs : W ⊆ Finset.Icc i j :=
      fun w he => Finset.mem_Icc.mpr ⟨Finset.min'_le _ _ he,Finset.le_max' _ _ he⟩
    have hc := Finset.card_le_card hs
    rw [Nat.card_Icc] at hc
    have he : W.card + i ≤ j+1 := by omega
    have hc' : (W.card:ℝ) + i ≤ j+1 := by exact_mod_cast he
    linarith only [mul_le_mul_of_nonneg_right hc' hd.le,(hw i hi).1,(hw j hj).2]
  · rw [Finset.not_nonempty_iff_eq_empty.mp h]; simp; linarith

/-- Every prefix copy contributes mass 4⁻ᵏ Pᵣ, and its left endpoint lies
within p of its original grid point. This uniform local mass bound uses no
independence and holds for all intervals, even those outside the unit interval. -/
theorem depthSupport_mesh (r k : ℕ) {t u v : ℝ} (ht : 1/2 ≤ t) (huv : u ≤ v) :
    volume.real (depthSupport (r+k) t ∩ Icc u v) ≤
      ((v-u) + 2*tilt t + 2*((4:ℝ)^k)⁻¹) * hit t r := by
  classical
  let d : ℝ := ((4:ℝ)^k)⁻¹
  let p := tilt t
  have hd : 0 < d := by unfold d; positivity
  have ht' : 0 ≤ t := by linarith
  have hp : 0 ≤ p := div_nonneg (sub_nonneg.mpr ht) (by linarith)
  let W := (Finset.range (4^k)).filter (fun i : ℕ => u-d-p ≤ i*d ∧ i*d ≤ v+p)
  have hw : (W.card:ℝ)*d ≤ (v-u)+2*p+2*d := by
    have h := grid_card (W := W) (L := u-d-p) (U := v+p) hd (by linarith)
      (fun i hi => (Finset.mem_filter.mp hi).2)
    linarith only [h]
  let B (i : ℕ) := prefixSurvivors k r i t ∩ Icc u v
  have hsub : depthSupport (r+k) t ∩ Icc u v ⊆ ⋃ i ∈ W, B i := by
    rintro x ⟨hZ,hx⟩
    obtain ⟨i,hi,hxi⟩ := (mem_prefixSurvivors_iff k r t x).mp hZ
    have hi' := Finset.mem_range.mp hi
    have he := abs_le.mp (prefixStart_grid_error ht k i hi')
    simp only [div_eq_mul_inv] at he
    have hpos := prefixSurvivors_subset k r i ht' hxi
    change prefixStart k i t ≤ x ∧ x ≤ prefixStart k i t + d at hpos
    change -p ≤ prefixStart k i t - i*d ∧ prefixStart k i t - i*d ≤ p at he
    have hiW : i ∈ W := Finset.mem_filter.mpr ⟨hi,by constructor <;> linarith only
      [hx.1,hx.2,hpos.1,hpos.2,he.1,he.2]⟩
    exact mem_iUnion₂.mpr ⟨i,hiW,hxi,hx⟩
  have hfin : volume (⋃ i ∈ W, B i) ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono (iUnion₂_subset fun _ _ => inter_subset_right)) measure_Icc_lt_top).ne
  calc
    _ ≤ _ := measureReal_mono hsub hfin
    _ ≤ ∑ i ∈ W, volume.real (B i) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _i ∈ W, d*hit t r := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← prefixSurvivors_length k r i ht']
      exact measureReal_mono inter_subset_left
        (lt_of_le_of_lt (measure_mono (prefixSurvivors_subset _ _ _ ht')) measure_Icc_lt_top).ne
    _ = (W.card*d)*hit t r := by simp [mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right hw (hit_nonneg ht' r)

end Favard
