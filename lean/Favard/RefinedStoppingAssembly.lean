import Favard.RefinedInverseDepth
import Favard.RefinedExterior
import Favard.RefinedMomentBins

/-! Supply the short and long inverse terms to the finite-rate exterior
summation. The remaining analytic hypotheses are the local square bounds. -/
noncomputable section
open MeasureTheory Set Filter
namespace Favard

/-- The local weighted inequality obtained by freezing the weight on the
spectral cells, together with the angular integral budget for R. -/
def refinedLocalEarlyTest (μ : Measure ℝ) (d : ℕ → ℝ → ℝ) (i k m : ℕ) (C : ℝ) : Prop :=
  ∃ R : ℝ → ℝ, (∀ᵐ t ∂μ, 0 < R t) ∧
    let Q := smoothQ d i m
    let w := fun t => refinedWeight (Q t) (d m t) (R t)
    Integrable w μ ∧
    refinedTest μ (fun t => w t*(smoothX d k m t^2/(d m t^(1/3:ℝ)*R t^(2/3:ℝ))+
      smoothQ d m (k+1) t^refinedP/refinedRho^m)) (C*∫ t, w t ∂μ) ∧
    refinedTest μ (fun t => R t/refinedTau^m) C

/-- The finite stopping rate bound follows from the smoothed local square
inputs and the real spatial moments, without any row coverage argument. -/
theorem exterior_rate_of_refined_local_tests_at {a b U S σ : ℝ} (ha : 1/2 < a) (hab : a < b) (hb : b ≤ 1)
    (hU : 1 ≤ U) (hS : 0 ≤ S) (hσ : 0 < σ)
    (hKL : σ^refinedH * refinedRho^(1-refinedH) < 1) {d : ℕ → ℝ → ℝ} (hd : ∀ j, ContinuousOn (d j) (Icc a b))
    (hc : ∀ t ∈ Icc a b, ∀ j, energyIncrement j t ≤ U*d j t ∧ d j t ≤ U*energyIncrement j t)
    (hsp : refinedSpatialInverseInput a b)
    (hEarly : ∀ k : ℕ, 1 ≤ k → ∀ i ≤ (k+2)/2,
      refinedLocalEarlyTest (volume.restrict (Ioc a b)) d i k ((k+2)/2) S)
    (hSquare : ∀ k : ℕ, 1 ≤ k → refinedTest (volume.restrict (Ioc a b))
      (fun t => smoothX d k ((k+2)/2) t^2/σ^((k+2)/2)) S) :
    exteriorRateBound a b := by
  obtain ⟨D,L,hL,hLong⟩ := refined_long_inverse_of_spatial ha hab hb hU hd hc hsp
  obtain ⟨T,hT,hShort⟩ := refined_short_inverse_of_spatial ha hab hb hU hd hc hsp
  let μ := volume.restrict (Ioc a b)
  let C := 1+S+L+2*T
  have hC : 1 ≤ C := by dsimp [C]; linarith
  have hSC : S ≤ C := by dsimp [C]; linarith
  have hSLC : S+L ≤ C := by dsimp [C]; linarith
  have hSTC : S+T+T ≤ C := by dsimp [C]; linarith
  have hρ : 1 ≤ refinedRho := by norm_num [refinedRho]
  have hD₀ : ∀ᵐ t ∂μ, ∀ j, 0 < d j t := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc a b) measurableSet_Ioc] with t ht j
    exact pos_of_mul_pos_right ((energyIncrement_pos j (ha.trans ht.1) (ht.2.trans hb)).trans_le
      (hc t (Ioc_subset_Icc_self ht) j).1) (zero_le_one.trans hU)
  refine exterior_rate_of_refined_tests_at ha hab.le hb hC hU hσ hKL hd hc D ?_ ?_
  · intro k hk i hi
    let m := (k+2)/2
    let P := ((k:ℝ)+1)^D
    let Q := smoothQ d i m
    obtain ⟨R,hR,hw,hLocal,hRA⟩ := hEarly k hk i hi
    let w := fun t => refinedWeight (Q t) (d m t) (R t)
    have hW : 0 ≤ ∫ t, w t ∂μ := by
      apply integral_nonneg_of_ae
      filter_upwards [hD₀,hR] with t ht hRt
      exact mul_nonneg (mul_nonneg (div_pos (ht _) (ht _)).le (Real.rpow_nonneg (ht m).le _)) (Real.rpow_nonneg hRt.le _)
    have hdiv : 0 < refinedInverseQuota P m i := by unfold refinedInverseQuota; dsimp [P]; positivity
    have hm : m ≤ k := by dsimp [m]; omega
    have hp : ((m:ℝ)+1)^D ≤ P := by
      dsimp [P]
      exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.succ_le_succ hm) _
    have hquota : refinedInverseQuota (((m:ℝ)+1)^D) m i ≤ refinedInverseQuota P m i := by
      unfold refinedInverseQuota
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp (by positivity)) (by positivity)
    obtain ⟨hI,hbnd⟩ := hLong i m hi
    have hLongI := hI.div_const (refinedInverseQuota P m i)
    have hLongB : (∫ t, (Q t^refinedP*(d i t)^refinedR)/refinedInverseQuota P m i ∂μ) ≤ L := by
      rw [integral_div]
      exact (div_le_iff₀ hdiv).mpr (hbnd.trans (mul_le_mul_of_nonneg_left hquota hL))
    refine ⟨R,hR,hw,⟨hLocal.1,hLocal.2.trans (mul_le_mul_of_nonneg_right hSC hW)⟩,?_⟩
    have hRAI : Integrable (fun t => R t/refinedTau^m) μ := hRA.1
    have hInt := hRAI.add hLongI
    refine ⟨hInt,?_⟩
    change (∫ t, R t/refinedTau^m + (Q t^refinedP*(d i t)^refinedR)/refinedInverseQuota P m i ∂μ) ≤ C
    rw [integral_add hRAI hLongI]
    exact (add_le_add hRA.2 hLongB).trans hSLC
  · intro k hk i hi hm_i
    let m := (k+2)/2
    let n := k+1
    have hn : n ≤ 2*m := by dsimp [n,m]; omega
    have hm : m ≤ n := by dsimp [n,m]; omega
    have hn' : n ≤ 2*i := by dsimp [m,n] at hm_i ⊢; omega
    have hi' : i ≤ n := by dsimp [n] at hi ⊢; omega
    have hmi : m ≤ i := by dsimp [m] at hm_i ⊢; omega
    have hb₀ : 0 < refinedRho^m := by positivity
    have hpack (j : ℕ) (hj : j ≤ n) (hj' : n ≤ 2*j) (hj₀ : m ≤ j) :
        refinedTest μ (fun t => (smoothQ d j n t)^refinedP/refinedRho^m) T := by
      obtain ⟨hi,hbnd⟩ := hShort j n hj hj'
      refine ⟨hi.div_const _,?_⟩
      rw [integral_div]
      exact (div_le_iff₀ hb₀).mpr (hbnd.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hρ (by omega)) hT))
    obtain ⟨hI₁,hI₁'⟩ := hpack i hi' hn' hmi
    obtain ⟨hI₂,hI₂'⟩ := hpack m hm hn le_rfl
    have hsquare : refinedTest μ (fun t => smoothX d k m t^2/σ^m) S := hSquare k hk
    obtain ⟨hX,hX'⟩ := hsquare
    refine ⟨(hX.add hI₁).add hI₂,?_⟩
    change (∫ t, smoothX d k m t^2/σ^m +
      (smoothQ d i n t)^refinedP/refinedRho^m + (smoothQ d m n t)^refinedP/refinedRho^m ∂μ) ≤ C
    have hAdd := integral_add (μ := μ) (hX.add hI₁) hI₂
    have hAdd' := integral_add hX hI₁
    simp only [Pi.add_apply] at hAdd hAdd'
    rw [hAdd, hAdd']
    exact (add_le_add (add_le_add hX' hI₁') hI₂').trans hSTC

theorem exterior_rate_of_refined_local_tests {a b U S : ℝ} (ha : 1/2 < a) (hab : a < b) (hb : b ≤ 1)
    (hU : 1 ≤ U) (hS : 0 ≤ S) {d : ℕ → ℝ → ℝ} (hd : ∀ j, ContinuousOn (d j) (Icc a b))
    (hc : ∀ t ∈ Icc a b, ∀ j, energyIncrement j t ≤ U*d j t ∧ d j t ≤ U*energyIncrement j t)
    (hsp : refinedSpatialInverseInput a b)
    (hEarly : ∀ k : ℕ, 1 ≤ k → ∀ i ≤ (k+2)/2,
      refinedLocalEarlyTest (volume.restrict (Ioc a b)) d i k ((k+2)/2) S)
    (hSquare : ∀ k : ℕ, 1 ≤ k → refinedTest (volume.restrict (Ioc a b))
      (fun t => smoothX d k ((k+2)/2) t^2/(9/16:ℝ)^((k+2)/2)) S) :
    exteriorRateBound a b :=
  exterior_rate_of_refined_local_tests_at ha hab hb hU hS (by norm_num)
    ((le_max_right refinedK1 refinedK2).trans_lt refined_multiplier_mem.2)
    hd hc hsp hEarly hSquare

theorem exterior_rate_of_refined_local_tests_weak_late {a b U S : ℝ} (ha : 1/2 < a) (hab : a < b) (hb : b ≤ 1)
    (hU : 1 ≤ U) (hS : 0 ≤ S) {d : ℕ → ℝ → ℝ} (hd : ∀ j, ContinuousOn (d j) (Icc a b))
    (hc : ∀ t ∈ Icc a b, ∀ j, energyIncrement j t ≤ U*d j t ∧ d j t ≤ U*energyIncrement j t)
    (hsp : refinedSpatialInverseInput a b)
    (hEarly : ∀ k : ℕ, 1 ≤ k → ∀ i ≤ (k+2)/2,
      refinedLocalEarlyTest (volume.restrict (Ioc a b)) d i k ((k+2)/2) S)
    (hSquare : ∀ k : ℕ, 1 ≤ k → refinedTest (volume.restrict (Ioc a b))
      (fun t => smoothX d k ((k+2)/2) t^2/(refinedTau^(2/3:ℝ))^((k+2)/2)) S) :
    exteriorRateBound a b :=
  exterior_rate_of_refined_local_tests_at ha hab hb hU hS (by positivity)
    (by simpa only [show 1-refinedH = (8/11:ℝ) by norm_num] using refined_weak_late_multiplier_mem.2)
    hd hc hsp hEarly hSquare

end Favard
