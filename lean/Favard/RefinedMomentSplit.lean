import Favard.RefinedMomentTransfer

/-! Expansion of a smoothed positive cost into the early and late moment tests. -/
noncomputable section
open MeasureTheory Set Finset
namespace Favard

def smoothQ (d : ℕ → ℝ → ℝ) (i n : ℕ) (t : ℝ) : ℝ := d i t/d n t
def smoothX (d : ℕ → ℝ → ℝ) (k m : ℕ) (t : ℝ) : ℝ := |d (k+1) t-d k t|/d m t
def smoothMixed (d : ℕ → ℝ → ℝ) (i k m : ℕ) (t : ℝ) : ℝ :=
  smoothQ d i (k+1) t * (smoothX d k m t * smoothQ d m (k+1) t)^(2*refinedH)

/-- Pointwise numerator expansion at q=1. Each mixed term retains the local rate. -/
theorem refined_cost_split {d : ℕ → ℝ → ℝ} {k m : ℕ} {t L : ℝ} (hd : ∀ i, 0 < d i t)
    (hL : 0 ≤ L) (h₀ : 1 ≤ L*d 0 t) :
    smoothCost d k t ≤ (L+2)*∑ i ∈ range (k+1), smoothMixed d i k m t := by
  let n := k+1
  let x := smoothX d k m t * smoothQ d m n t
  have hx : x = |d n t-d k t|/d n t := by
    dsimp [x,smoothX,smoothQ,n]; field_simp [(hd _).ne']
  let z := max (1-d n t/d k t) 0
  have hz : 0 ≤ z := le_max_right _ _
  have hz1 : z ≤ 1 := max_le (by linarith [div_nonneg (hd n).le (hd k).le]) zero_le_one
  have hzX : z ≤ x := by
    rw [hx]
    by_cases h : d n t ≤ d k t
    · apply max_le _ (div_nonneg (abs_nonneg _) (hd _).le)
      rw [abs_of_nonpos (sub_nonpos.mpr h),show -(d n t-d k t)=d k t-d n t by ring]
      rw [show 1-d n t/d k t=(d k t-d n t)/d k t by field_simp [(hd k).ne']]
      exact div_le_div_of_nonneg_left (sub_nonneg.mpr h) (hd _) h
    · have hv : 1 ≤ d n t/d k t := (one_le_div (hd k)).mpr (le_of_not_ge h)
      simpa [z,max_eq_right (sub_nonpos.mpr hv)] using div_nonneg (abs_nonneg (d n t-d k t)) (hd n).le
  have hzY : z ≤ x^(2*refinedH) := by
    calc
      z = z^(1:ℝ) := (Real.rpow_one z).symm
      _ ≤ z^(2*refinedH) := Real.rpow_le_rpow_of_exponent_ge' hz hz1 (by norm_num [refinedH]) (by norm_num [refinedH])
      _ ≤ _ := Real.rpow_le_rpow hz hzX (by norm_num [refinedH])
  have hdiff : max (1/d n t-1/d k t) 0 = z/d n t := by
    dsimp [z]; rw [← max_div_div_right (hd n).le,zero_div]
    congr 1; field_simp [(hd n).ne',(hd k).ne']
  let S := ∑ i ∈ range n, d i t
  have hS : d 0 t ≤ S := single_le_sum (fun i _ => (hd i).le) (mem_range.mpr (by dsimp [n]; omega))
  have he : smoothEnergy d n t ≤ (L+2)*S := by dsimp [smoothEnergy]; nlinarith only [h₀,mul_le_mul_of_nonneg_left hS hL]
  change smoothEnergy d n t * max (1/d n t-1/d k t) 0 ≤ _
  rw [hdiff]
  have hS₀ := (hd 0).le.trans hS
  calc
    _ ≤ ((L+2)*S)*(x^(2*refinedH)/d n t) := mul_le_mul he (div_le_div_of_nonneg_right hzY (hd n).le)
      (div_nonneg hz (hd n).le) (by positivity)
    _ = _ := by change (L+2)*S*(x^(2*refinedH)/d n t) = (L+2)*∑ i ∈ range n, (d i t/d n t)*x^(2*refinedH); rw [← sum_mul,← sum_div]; dsimp [S]; ring

/-- A geometric input for each actual mixed moment implies summability of the complete positive costs. -/
theorem refined_summable_of_mixed_at {a b C L K : ℝ} {d : ℕ → ℝ → ℝ}
    (hK : 0 < K ∧ K < 1) (hC : 0 ≤ C) (hL : 0 ≤ L) (D : ℕ)
    (hd : ∀ t ∈ Ioc a b, ∀ i, 0 < d i t) (h₀ : ∀ t ∈ Ioc a b, 1 ≤ L*d 0 t)
    (hc : ∀ k, IntegrableOn (smoothCost d k) (Ioc a b))
    (hm : ∀ i k m, IntegrableOn (smoothMixed d i k m) (Ioc a b))
    (hstep : ∀ k : ℕ, 1 ≤ k → ∀ i < k+1, (∫ t in Ioc a b, smoothMixed d i k ((k+2)/2) t) ≤
      C*((k:ℝ)+1)^D*K^(k/2) *
        (1+∑ u ∈ range k, ∫ t in Ioc a b, smoothCost d u t)) :
    Summable fun k => ∫ t in Ioc a b, smoothCost d k t := by
  let B := fun k => ∫ t in Ioc a b, smoothCost d k t
  have hB (k) : 0 ≤ B k := integral_nonneg_of_ae (by
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioc a b) measurableSet_Ioc] with t ht
    exact smoothCost_nonneg (fun i => (hd t ht i).le) k)
  let c := fun k : ℕ => ((L+2)*C)*(((k:ℝ)+1)^(D+1)*K^(k/2)) + if k=0 then B 0 else 0
  have hs : Summable c := ((summable_poly_half_geometric (D+1) hK.1 hK.2).mul_left ((L+2)*C)).add
    (summable_of_ne_finset_zero (s:={0}) (fun i hi => by simp_all))
  apply reciprocal_discrete_gronwall hB (c:=c) (fun k => by
    dsimp [c]; apply add_nonneg (by positivity [hK.1]); split <;> simp [hB]) hs
  intro k; by_cases hk : k=0
  · subst k; simp [c]; nlinarith
  let m := (k+2)/2
  have hsum := integral_finsetSum (μ:=volume.restrict (Ioc a b)) (s:=range (k+1))
    (fun i _ => hm i k m)
  have hbound : B k ≤ (L+2)*∑ i ∈ range (k+1), ∫ t in Ioc a b, smoothMixed d i k m t := by
    rw [← hsum,← integral_const_mul]
    apply integral_mono_ae (hc k) ((integrable_finsetSum _ (fun i _ => hm i k m)).const_mul _)
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioc a b) measurableSet_Ioc] with t ht
    exact refined_cost_split (hd t ht) hL (h₀ t ht)
  apply hbound.trans
  apply (mul_le_mul_of_nonneg_left (sum_le_sum (s:=range (k+1)) (fun i hi => hstep k (by omega) i (mem_range.mp hi))) (by linarith : 0 ≤ L+2)).trans_eq
  simp [c,hk,pow_succ,B]; ring

theorem refined_summable_of_mixed {a b C L : ℝ} {d : ℕ → ℝ → ℝ} (hC : 0 ≤ C) (hL : 0 ≤ L) (D : ℕ)
    (hd : ∀ t ∈ Ioc a b, ∀ i, 0 < d i t) (h₀ : ∀ t ∈ Ioc a b, 1 ≤ L*d 0 t)
    (hc : ∀ k, IntegrableOn (smoothCost d k) (Ioc a b))
    (hm : ∀ i k m, IntegrableOn (smoothMixed d i k m) (Ioc a b))
    (hstep : ∀ k : ℕ, 1 ≤ k → ∀ i < k+1, (∫ t in Ioc a b, smoothMixed d i k ((k+2)/2) t) ≤
      C*((k:ℝ)+1)^D*(max refinedK1 refinedK2)^(k/2) *
        (1+∑ u ∈ range k, ∫ t in Ioc a b, smoothCost d u t)) :
    Summable fun k => ∫ t in Ioc a b, smoothCost d k t :=
  refined_summable_of_mixed_at refined_multiplier_mem hC hL D hd h₀ hc hm hstep

end Favard
