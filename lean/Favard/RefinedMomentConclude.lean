import Favard.RefinedMomentIntegral

/-! Smoothed positive-sum criterion and its original-energy consequence on the refined windows. -/
noncomputable section
open Set Finset MeasureTheory
namespace Favard

/-- The weighted bin tests and long inverse comparison imply actual summability for the
positive variations of the smoothed rates. Constants are uniform over all depths. -/
theorem refined_smooth_summable_at {a b C σ : ℝ} (hab : a ≤ b) (hC : 1 ≤ C)
    (hσ : 0 < σ) (hKL : σ^refinedH * refinedRho^(1-refinedH) < 1)
    {d : ℕ → ℝ → ℝ} (hd : ∀ j, ContinuousOn (d j) (Icc a b)) (hp : ∀ t ∈ Icc a b, ∀ j, 0 < d j t)
    (D : ℕ)
    (hEarly : ∀ k : ℕ, 1 ≤ k → ∀ i ≤ (k+2)/2, refinedEarlyTest (volume.restrict (Ioc a b))
      d i k ((k+2)/2) (((k:ℝ)+1)^D) C)
    (hLate : ∀ k : ℕ, 1 ≤ k → ∀ i < k+1, (k+2)/2 < i →
      refinedLateTestAt (volume.restrict (Ioc a b)) d i k ((k+2)/2) σ C) :
    Summable fun k => ∫ t in Ioc a b, smoothCost d k t := by
  let μ := volume.restrict (Ioc a b)
  have hf : IsFiniteMeasure μ := by dsimp [μ]; infer_instance
  have hν := measureReal_nonneg (μ:=μ) (s:=univ)
  have hp' : ∀ᵐ t ∂μ, ∀ i, 0 < d i t := (ae_restrict_mem (μ:=volume) measurableSet_Ioc).mono
    (fun t ht => hp t (Ioc_subset_Icc_self ht))
  have invc (j : ℕ) : ContinuousOn (fun t => 1/d j t) (Icc a b) := continuousOn_const.div (hd _)
    (fun t ht => (hp t ht j).ne')
  obtain ⟨u,hu,hum⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) (invc 0)
  let L := 1/d 0 u
  have hL : 0 ≤ L := one_div_nonneg.mpr (hp _ hu _).le
  have h₀ : ∀ t ∈ Ioc a b, 1 ≤ L*d 0 t := fun t ht => (div_le_iff₀ (hp t (Ioc_subset_Icc_self ht) 0)).mp (hum (Ioc_subset_Icc_self ht))
  have hc (k) : Integrable (smoothCost d k) μ := by
    have he : ContinuousOn (smoothEnergy d (k+1)) (Icc a b) := continuousOn_const.add (continuousOn_const.mul (continuousOn_finsetSum (range (k+1)) (fun j _ => hd j)))
    exact ((he.mul (((invc _).sub (invc _)).sup continuousOn_const)).intervalIntegrable_of_Icc hab).1
  have qcont (i m : ℕ) : ContinuousOn (smoothQ d i m) (Icc a b) := (hd i).div (hd m) (fun t ht => (hp t ht m).ne')
  have hm (i k m) : Integrable (smoothMixed d i k m) μ := by
    have hx : ContinuousOn (smoothX d k m) (Icc a b) := ((hd _).sub (hd _)).abs.div (hd _) (fun t ht => (hp t ht _).ne')
    exact (((qcont i (k+1)).mul ((hx.mul (qcont m (k+1))).rpow_const (fun _ _ => Or.inr (by norm_num [refinedH])))).intervalIntegrable_of_Icc hab).1
  let B := C*(C+1+μ.real univ)
  have hB : 1 ≤ B := one_le_mul_of_one_le_of_one_le hC (by linarith)
  have hCB : C ≤ B := le_mul_of_one_le_right (zero_le_one.trans hC) (by linarith)
  let KL := σ^refinedH * refinedRho^(1-refinedH)
  let K := max refinedK1 KL
  have hK1 : 0 < refinedK1 := by unfold refinedK1; positivity
  have hK2 : 0 ≤ KL := by dsimp [KL]; positivity
  have hK : 0 < K ∧ K < 1 := ⟨hK1.trans_le (le_max_left _ _),
    max_lt ((le_max_left refinedK1 refinedK2).trans_lt refined_multiplier_mem.2) hKL⟩
  apply refined_summable_of_mixed_at hK (zero_le_one.trans hB) hL D
    (fun t ht => hp t (Ioc_subset_Icc_self ht)) h₀ hc hm
  intro k hk i hi
  let m := (k+2)/2
  let P := ((k:ℝ)+1)^D
  let V := refinedHistoryPrefix μ d k
  have hm1 : m ≤ k := by dsimp [m]; omega
  have hP : 1 ≤ P := one_le_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) k])
  have hV : 1 ≤ V := by
    apply le_add_of_nonneg_right; apply sum_nonneg; intro _ _; apply integral_nonneg_of_ae
    exact hp'.mono fun _ ht => smoothCost_nonneg (fun l => (ht l).le) _
  have hKm : K^m ≤ K^(k/2) := pow_le_pow_of_le_one hK.1.le hK.2.le (by dsimp [m]; omega)
  change _ ≤ B*P*K^(k/2)*V
  by_cases h : i ≤ m
  · have hQ : refinedTest μ (smoothQ d i m) ((1+μ.real univ)*V) :=
      ⟨((qcont i m).intervalIntegrable_of_Icc hab).1,refined_Q_integral hp' hc h hm1 ((qcont i m).intervalIntegrable_of_Icc hab).1⟩
    have ht := refined_early_integral hp' h hP hV (zero_le_one.trans hC) hQ (hm _ _ _) (hEarly k hk i h)
    have hbase := (pow_le_pow_left₀ hK1.le (le_max_left refinedK1 KL) m).trans hKm
    apply ht.trans; change B*P*V*refinedK1^m ≤ _
    calc
      _ ≤ B*P*V*K^(k/2) := mul_le_mul_of_nonneg_left hbase (by positivity)
      _ = _ := by ring
  · have ht := refined_late_integral_at hp' hσ (hm _ _ _) (hLate k hk i hi (lt_of_not_ge h))
    apply ht.trans
    have hbase := (pow_le_pow_left₀ hK2 (le_max_right refinedK1 KL) m).trans hKm
    have hfac : C ≤ B*P*V := hCB.trans ((le_mul_of_one_le_right (zero_le_one.trans hB) hP).trans
      (le_mul_of_one_le_right (by positivity) hV))
    calc
      _ ≤ K^(k/2)*(B*P*V) := mul_le_mul hbase hfac (zero_le_one.trans hC) (pow_nonneg hK.1.le _)
      _ = _ := by ring

theorem refined_smooth_summable {a b C : ℝ} (hab : a ≤ b) (hC : 1 ≤ C)
    {d : ℕ → ℝ → ℝ} (hd : ∀ j, ContinuousOn (d j) (Icc a b)) (hp : ∀ t ∈ Icc a b, ∀ j, 0 < d j t)
    (D : ℕ)
    (hEarly : ∀ k : ℕ, 1 ≤ k → ∀ i ≤ (k+2)/2, refinedEarlyTest (volume.restrict (Ioc a b))
      d i k ((k+2)/2) (((k:ℝ)+1)^D) C)
    (hLate : ∀ k : ℕ, 1 ≤ k → ∀ i < k+1, (k+2)/2 < i →
      refinedLateTest (volume.restrict (Ioc a b)) d i k ((k+2)/2) C) :
    Summable fun k => ∫ t in Ioc a b, smoothCost d k t :=
  refined_smooth_summable_at hab hC (by norm_num)
    ((le_max_right refinedK1 refinedK2).trans_lt refined_multiplier_mem.2) hd hp D hEarly hLate

/-- On any refined window that satisfies (3), (6), the short inverse tests and (7), the
conclusion is a single integrable majorant for all original energy/rate ratios. -/
theorem refined_original_majorant_at {a b C U σ : ℝ} (ha : 1/2 < a) (hab : a ≤ b) (hb : b ≤ 1)
    (hC : 1 ≤ C) (hU : 1 ≤ U) (hσ : 0 < σ) (hKL : σ^refinedH * refinedRho^(1-refinedH) < 1)
    {d : ℕ → ℝ → ℝ} (hd : ∀ j, ContinuousOn (d j) (Icc a b))
    (hc : ∀ t ∈ Icc a b, ∀ j, energyIncrement j t ≤ U*d j t ∧ d j t ≤ U*energyIncrement j t)
    (D : ℕ)
    (hEarly : ∀ k : ℕ, 1 ≤ k → ∀ i ≤ (k+2)/2, refinedEarlyTest (volume.restrict (Ioc a b))
      d i k ((k+2)/2) (((k:ℝ)+1)^D) C)
    (hLate : ∀ k : ℕ, 1 ≤ k → ∀ i < k+1, (k+2)/2 < i →
      refinedLateTestAt (volume.restrict (Ioc a b)) d i k ((k+2)/2) σ C) :
    ∃ W : ℝ → ℝ, IntegrableOn W (Ioc a b) ∧
      ∀ᵐ t ∂volume.restrict (Ioc a b), 0 ≤ W t ∧ ∀ j k : ℕ, j ≤ k →
        energy j t / energyIncrement k t ≤ U^2*(2*j+W t) := by
  apply original_majorant_of_smooth_summability ha hab hb hU hd hc
  apply refined_smooth_summable_at hab hC hσ hKL hd _ D hEarly hLate
  intro t ht j
  exact pos_of_mul_pos_right ((energyIncrement_pos j (ha.trans_le ht.1) (ht.2.trans hb)).trans_le (hc t ht j).1) (zero_le_one.trans hU)

theorem refined_original_majorant {a b C U : ℝ} (ha : 1/2 < a) (hab : a ≤ b) (hb : b ≤ 1)
    (hC : 1 ≤ C) (hU : 1 ≤ U) {d : ℕ → ℝ → ℝ} (hd : ∀ j, ContinuousOn (d j) (Icc a b))
    (hc : ∀ t ∈ Icc a b, ∀ j, energyIncrement j t ≤ U*d j t ∧ d j t ≤ U*energyIncrement j t)
    (D : ℕ)
    (hEarly : ∀ k : ℕ, 1 ≤ k → ∀ i ≤ (k+2)/2, refinedEarlyTest (volume.restrict (Ioc a b))
      d i k ((k+2)/2) (((k:ℝ)+1)^D) C)
    (hLate : ∀ k : ℕ, 1 ≤ k → ∀ i < k+1, (k+2)/2 < i →
      refinedLateTest (volume.restrict (Ioc a b)) d i k ((k+2)/2) C) :
    ∃ W : ℝ → ℝ, IntegrableOn W (Ioc a b) ∧
      ∀ᵐ t ∂volume.restrict (Ioc a b), 0 ≤ W t ∧ ∀ j k : ℕ, j ≤ k →
        energy j t / energyIncrement k t ≤ U^2*(2*j+W t) :=
  refined_original_majorant_at ha hab hb hC hU (by norm_num)
    ((le_max_right refinedK1 refinedK2).trans_lt refined_multiplier_mem.2) hd hc D hEarly hLate

end Favard
