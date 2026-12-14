import Favard.LaggedRunInduction

/-! Assembly of the actual delayed lower runs on each of the six early-history layers. -/

noncomputable section
open Set Finset MeasureTheory
namespace Favard

theorem laggedStageDiscrepancy_nonneg (i : ℕ) (h a : ℝ) (ha : 0 < a)
    (hk : (i:ℝ)+a*h=(1+a)*((i:ℝ)-1)) :
    0 ≤ laggedStageDiscrepancy i h a := by
  have hA : 0 < 1+a := by linarith
  let p : ℝ := 1/(1+a)
  let q : ℝ := a/(1+a)
  have hp : 0 < p := div_pos zero_lt_one hA
  have hq : 0 < q := div_pos ha hA
  have hpq : p+q=1 := by dsimp [p,q]; field_simp
  have he : (i:ℝ)-1=p*i+q*h := by
    dsimp [p,q]
    field_simp
    linarith only [hk]
  have hnon := laggedRunDiscrepancy_nonneg hp hq hpq he
  have hd : (1+a)*laggedRunDiscrepancy (i:ℝ) h ((i:ℝ)-1) p q =
      laggedStageDiscrepancy i h a := by
    dsimp [p,q,laggedRunDiscrepancy,laggedStageDiscrepancy]
    field_simp [hA.ne']
  rw [← hd]
  exact mul_nonneg hA.le hnon

/-- The layerwise angular estimates after the finite exceptional unions.
The listed envelopes refer only to the actual finite-word ratios. -/
def laggedLayerPointwiseInput (costs : Fin 6 → LaggedLowerCosts) (A C H W : ℝ) (d : ℕ) : Prop :=
  ∀ (n : ℕ) (w : ℝ), W ≤ w → ∃ bad : Fin 6 → Set ℝ,
    (∀ i, (volume.restrict (Ioc laggedFirstGapLeft laggedFirstGapRight)).real (bad i) ≤
      H*((n:ℝ)+1)^d*Real.exp (-w)) ∧
    ∀ (i : Fin 6) (t : ℝ), t ∈ Ioc laggedFirstGapLeft laggedFirstGapRight → t ∉ bad i →
      (laggedHistoryLeft i = 0 ∨ laggedHistoryThreshold w (laggedHistoryLeft i) <
        laggedT (min n ⌈laggedHistoryBeta*w⌉₊) (laggedU t)) →
      laggedT (min n ⌈laggedHistoryBeta*w⌉₊) (laggedU t) ≤
        laggedHistoryThreshold w (laggedHistoryRight i) →
      LaggedLowerPointwise (costs i) 192 n w t A C

theorem laggedFirstGapLowerRuns_of_pointwise {A C H W₀ : ℝ} {d : ℕ}
    (costs : Fin 6 → LaggedLowerCosts) (hA : 0 < A) (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hvalid : ∀ i, (costs i).Valid 192)
    (hend : ∀ i, (costs i).long 192 ≤ (laggedHistoryLong i:ℝ)/1000000000)
    (hpoint : laggedLayerPointwiseInput costs A C H W₀ d) : laggedFirstGapLowerRuns := by
  choose Wi hWi hrun using fun i => laggedAllLongStages (hvalid i) (le_rfl : 192 ≤ 192) hA hC (i:=192) le_rfl
  let W := max (max 1 W₀) (∑ i, Wi i)
  refine ⟨1,le_rfl,H,hH,d,W,(zero_le_one.trans (le_max_left _ _)).trans (le_max_left _ _),?_⟩
  intro n w hw
  have hWW : max 1 W₀ ≤ w := (le_max_left _ _).trans hw
  have hw₀ : 0 ≤ w := zero_le_one.trans ((le_max_left _ _).trans hWW)
  obtain ⟨bad,hbad,hgood⟩ := hpoint n w ((le_max_right _ _).trans hWW)
  refine ⟨bad,hbad,?_⟩
  intro i t ht hbad' hlo hhi k hk
  have htc : t ∈ Icc laggedFirstGapLeft laggedFirstGapRight := Ioc_subset_Icc_self ht
  obtain ⟨hjk,hkn⟩ := Finset.mem_Icc.mp hk
  let j := min n ⌈laggedHistoryBeta*w⌉₊
  change j ≤ k at hjk
  simp only [div_one]
  by_cases hj : j = n
  · have hkn' : k = n := le_antisymm hkn (hj ▸ hjk)
    subst k
    rw [div_self (laggedRate_pos_first_gap n htc).ne']
    apply Real.exp_le_one_iff.mpr
    exact neg_nonpos.mpr (mul_nonneg (by positivity) hw₀)
  · have hceil : ⌈laggedHistoryBeta*w⌉₊ ≤ n := by
      by_contra! h
      exact hj (min_eq_left h.le)
    have hj' : j = ⌈laggedHistoryBeta*w⌉₊ := min_eq_right hceil
    have hβ : laggedHistoryBeta*w ≤ (k:ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (hj' ▸ hjk))
    have hw' : Wi i ≤ w := (Finset.single_le_sum (f:=Wi)
      (fun l _ => zero_le_one.trans (hWi l)) (Finset.mem_univ i)).trans
      ((le_max_right _ _).trans hw)
    have h := hrun i w hw' (P:=List.replicate k 192) (b:=n-k) htc
      (hgood i t ht hbad' hlo hhi) ⟨k,rfl⟩
      (by simpa using hβ) (by simp [Nat.add_sub_of_le hkn])
    have h' := (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg (hend i)) hw₀)).trans h
    change Real.exp (-((laggedHistoryLong i:ℝ)/1000000000)*w) ≤
      laggedRunD (List.replicate k (192:ℝ) ++ List.replicate (n-k) (192:ℝ)) t /
        laggedRunD (List.replicate k (192:ℝ)) t at h'
    rw [← List.replicate_add, Nat.add_sub_of_le hkn, laggedRunD_original, laggedRunD_original] at h'
    simpa only [neg_mul] using h'

end Favard
