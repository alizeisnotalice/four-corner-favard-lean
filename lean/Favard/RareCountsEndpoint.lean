import Favard.RareCountsBoxes

/-! The transverse cost at a single first divergence, for marked and ordinary words. -/
noncomputable section
open Set MeasureTheory Filter
namespace Favard

def rareEndpoint (s q : Bool) (k l : ℕ) (p : ℝ) :=
  ∫ y in Icc 0 (4*p), rareCount s k (signedSlope p) y * rareCount q l (signedSlope p) (4*p-y)

theorem rareEndpoint_nonneg (s q : Bool) (k l : ℕ) (p : ℝ) :
    0 ≤ rareEndpoint s q k l p := setIntegral_nonneg measurableSet_Icc
      (fun _ _ => mul_nonneg (rareCount_nonneg ..) (rareCount_nonneg ..))

theorem rareEndpoint_comm (s q : Bool) (k l : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    rareEndpoint s q k l p = rareEndpoint q s l k p := by
  let f (y : ℝ) := rareCount q l (signedSlope p) y * rareCount s k (signedSlope p) (4*p-y)
  have he (y : ℝ) : rareCount s k (signedSlope p) y * rareCount q l (signedSlope p) (4*p-y)
      = f (4*p-y) := by
    simp only [f,sub_sub_cancel,mul_comm]
  have hp' : 0 ≤ 4*p := by positivity
  simp only [rareEndpoint,he]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hp',
    intervalIntegral.integral_comp_sub_left f,sub_self,sub_zero,
    intervalIntegral.integral_of_le hp', ← integral_Icc_eq_integral_Ioc]


private def pairEnv (s q : Bool) (k l : ℕ) (b : ℝ) (ij : (ℕ × ℕ) × (ℕ × ℕ)) :=
  rarePairMajorant (rareAnchor s k b ij.1) (prefixCoeff k ij.1.1) (rareBandWidth s k b)
    (rareAnchor q l b ij.2) (prefixCoeff l ij.2.1) (rareBandWidth q l b)

private theorem pairEnv_nonneg (s q : Bool) (k l : ℕ) {b : ℝ} (hb : 0 ≤ b)
    (ij : (ℕ × ℕ) × (ℕ × ℕ)) (p : ℝ) : 0 ≤ pairEnv s q k l b ij p :=
  rarePairMajorant_nonneg (rareBandWidth_nonneg _ _ hb) (rareBandWidth_nonneg _ _ hb) ..

private theorem boxes_coeff (mark : Bool) (k : ℕ) (b : ℝ) {ic : ℕ × ℕ}
    (hi : ic ∈ rareBoxes mark k b) : |prefixCoeff k ic.1| ≤ 1 :=
  (hasTiles_prefixCoeff k).1 _ (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_product.mp hi).1).1)

theorem rareEndpoint_shell (s q : Bool) (k l : ℕ) {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1/8) :
    (∫ p in Icc b (2*b), rareEndpoint s q k l p) ≤
    (((rareBoxes s k b).card : ℝ) * rareBandWidth s k b) *
    (((rareBoxes q l b).card : ℝ) * rareBandWidth q l b) := by
  classical
  let E := rareBoxes s k b ×ˢ rareBoxes q l b
  let f ij := pairEnv s q k l b ij
  have hi (ij) : Integrable (f ij) := rarePairMajorant_integrable ..
  have hn (ij) (p : ℝ) : 0 ≤ f ij p := pairEnv_nonneg _ _ _ _ hb.le ij p
  have hc (ij) (hij : ij ∈ E) : 2 ≤ 4-prefixCoeff k ij.1.1-prefixCoeff l ij.2.1 := by
    obtain ⟨hi,hj⟩ := Finset.mem_product.mp hij
    linarith only [(abs_le.mp (boxes_coeff _ _ _ hi)).2, (abs_le.mp (boxes_coeff _ _ _ hj)).2]
  have hbound (p : ℝ) (hp : p ∈ Icc b (2*b)) : rareEndpoint s q k l p ≤ ∑ ij ∈ E, f ij p := by
    let g (ij : (ℕ × ℕ) × (ℕ × ℕ)) (y : ℝ) :=
      rareWordBox s k b ij.1 p y * rareWordBox q l b ij.2 p (4*p-y)
    have hg (ij) : Integrable (g ij) := rareBox_pair_integrable ..
    have hg₀ (ij) (y : ℝ) : 0 ≤ g ij y := mul_nonneg (rareWordBox_nonneg ..) (rareWordBox_nonneg ..)
    have hsum := integrable_finsetSum E fun ij _ => hg ij
    calc
      _ ≤ ∫ y in Icc 0 (4*p), ∑ ij ∈ E, g ij y := by
        refine setIntegral_mono_of_nonneg (fun _ _ => mul_nonneg (rareCount_nonneg ..) (rareCount_nonneg ..))
          ?_ hsum.integrableOn
        intro y hy
        have hy' : 4*p-y ∈ Icc 0 (4*p) := ⟨sub_nonneg.mpr hy.2, sub_le_self _ hy.1⟩
        have h := mul_le_mul (rareCount_le_boxes s k hb hb' hp hy)
          (rareCount_le_boxes q l hb hb' hp hy') (rareCount_nonneg ..)
          (Finset.sum_nonneg fun _ _ => rareWordBox_nonneg ..)
        rw [Finset.sum_mul] at h
        simp_rw [Finset.mul_sum] at h
        simpa only [E, g, Finset.sum_product] using h
      _ ≤ ∫ y, ∑ ij ∈ E, g ij y := setIntegral_le_integral hsum
        (Eventually.of_forall fun y => Finset.sum_nonneg fun ij _ => hg₀ ij y)
      _ ≤ _ := by
        rw [integral_finsetSum E (fun ij _ => hg ij)]
        exact Finset.sum_le_sum fun ij hij => rareBox_pair_bound _ _ _ _ _ _ _ (hc ij hij)
          (rareBandWidth_nonneg _ _ hb.le) (rareBandWidth_nonneg _ _ hb.le)
  have hsum := integrable_finsetSum E fun ij _ => hi ij
  calc
    _ ≤ ∫ p in Icc b (2*b), ∑ ij ∈ E, f ij p :=
      setIntegral_mono_of_nonneg (fun _ _ => rareEndpoint_nonneg ..) hbound hsum.integrableOn
    _ ≤ ∫ p, ∑ ij ∈ E, f ij p := setIntegral_le_integral hsum
      (Eventually.of_forall fun p => Finset.sum_nonneg fun ij _ => hn ij p)
    _ ≤ ∑ _ij ∈ E, rareBandWidth s k b * rareBandWidth q l b := by
      rw [integral_finsetSum E (fun ij _ => hi ij)]
      exact Finset.sum_le_sum fun ij hij => rarePairMajorant_mass _ _ _ _ _ _ (hc ij hij)
        (rareBandWidth_nonneg _ _ hb.le) (rareBandWidth_nonneg _ _ hb.le)
    _ = _ := by simp [E]; ring

/-- O(b^4) joint spatial and angular area per divergence for two changes. -/
theorem rareEndpoint_two_changes (k l : ℕ) {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1/8) :
    (∫ p in Icc b (2*b), rareEndpoint true true k l p) ≤ 63504*b^4 := by
  have h1 := rareBoxes_mass true k hb.le (by intro h; cases h)
  have h2 := rareBoxes_mass true l hb.le (by intro h; cases h)
  refine (rareEndpoint_shell true true k l hb hb').trans ?_
  refine (mul_le_mul h1 h2 (mul_nonneg (Nat.cast_nonneg _) (rareBandWidth_nonneg _ _ hb.le))
    (by simp [rarePulseWidth]; positivity)).trans_eq ?_
  simp only [rarePulseWidth,ite_true]; ring

end Favard
