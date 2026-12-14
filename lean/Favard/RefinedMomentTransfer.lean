import Favard.RefinedMoment

/-! From the summable positive variations of a comparable smoothed family to the original energies. -/
noncomputable section
open Set MeasureTheory Filter Finset
open scoped ENNReal
namespace Favard

def smoothEnergy (d : ℕ → ℝ → ℝ) (n : ℕ) (t : ℝ) : ℝ := 1 + 2*∑ i ∈ range n, d i t
def smoothCost (d : ℕ → ℝ → ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  smoothEnergy d (k+1) t * max (1/d (k+1) t - 1/d k t) 0

theorem smooth_ratio_bound {d : ℕ → ℝ → ℝ} {t : ℝ} (hd : ∀ k, 0 < d k t) {j k : ℕ} (hjk : j ≤ k) :
    smoothEnergy d j t / d k t ≤ 1/d 0 t + 2*j + ∑ i ∈ range k, smoothCost d i t := by
  have hpos (j : ℕ) : 0 ≤ smoothEnergy d j t := by
    unfold smoothEnergy; positivity [sum_nonneg (s:=range j) (fun i _ => (hd i).le)]
  have hS (i : ℕ) : smoothEnergy d (i+1) t = smoothEnergy d i t + 2*d i t := by simp [smoothEnergy,sum_range_succ]; ring
  have hmono : Monotone fun i => smoothEnergy d i t := monotone_nat_of_le_succ (fun i => by rw [hS]; linarith [hd i])
  induction k generalizing j with
  | zero =>
    obtain rfl : j=0 := by omega
    simp [smoothEnergy]
  | succ k ih =>
    rw [sum_range_succ,← add_assoc]
    have hs (i : ℕ) (hi : i ≤ k+1) : smoothEnergy d i t/d (k+1) t - smoothEnergy d i t/d k t ≤ smoothCost d k t := by
      calc
        _ = smoothEnergy d i t * (1/d (k+1) t-1/d k t) := by ring
        _ ≤ smoothEnergy d i t * max (1/d (k+1) t-1/d k t) 0 := mul_le_mul_of_nonneg_left (le_max_left _ _) (hpos i)
        _ ≤ _ := mul_le_mul_of_nonneg_right (hmono hi) (le_max_right _ _)
    rcases Nat.eq_or_lt_of_le hjk with rfl | hj
    · have h := hs (k+1) le_rfl
      have he : smoothEnergy d (k+1) t/d k t = smoothEnergy d k t/d k t + 2 := by
        rw [hS,add_div,mul_div_cancel_right₀ _ (hd k).ne']
      rw [he] at h; push_cast; linarith only [h,ih (le_refl k)]
    · linarith only [hs j hj.le,ih (Nat.le_of_lt_succ hj)]

theorem smoothCost_nonneg {d : ℕ → ℝ → ℝ} {t : ℝ} (hd : ∀ i, 0 ≤ d i t) (k : ℕ) :
    0 ≤ smoothCost d k t := by unfold smoothCost smoothEnergy; positivity [sum_nonneg (s:=range (k+1)) (fun i _ => hd i)]

/-- A common integrable majorant for every original ratio follows from one-sided summability
for comparable smooth rates, without any limiting assumption on those rates. -/
theorem original_majorant_of_smooth_summability {a b U : ℝ} (ha : 1/2 < a) (hab : a ≤ b) (hb : b ≤ 1)
    {d : ℕ → ℝ → ℝ} (hU : 1 ≤ U) (hd : ∀ i, ContinuousOn (d i) (Icc a b))
    (hc : ∀ t ∈ Icc a b, ∀ i, energyIncrement i t ≤ U*d i t ∧ d i t ≤ U*energyIncrement i t)
    (hS : Summable fun k => ∫ t in Ioc a b, smoothCost d k t) :
    ∃ W : ℝ → ℝ, IntegrableOn W (Ioc a b) ∧
      ∀ᵐ t ∂volume.restrict (Ioc a b), 0 ≤ W t ∧ ∀ j k : ℕ, j ≤ k →
        energy j t / energyIncrement k t ≤ U^2*(2*j+W t) := by
  let μ := volume.restrict (Ioc a b)
  have hU₀ := zero_lt_one.trans_le hU
  have hpos {t} (ht : t ∈ Icc a b) (i : ℕ) : 0 < d i t :=
    pos_of_mul_pos_right ((energyIncrement_pos i (ha.trans_le ht.1) (ht.2.trans hb)).trans_le (hc t ht i).1) hU₀.le
  have hme (j : ℕ) : ContinuousOn (smoothEnergy d j) (Icc a b) :=
    continuousOn_const.add (continuousOn_const.mul (continuousOn_finsetSum (range j) (fun i _ => hd i)))
  have hinv (i : ℕ) : ContinuousOn (fun t => 1/d i t) (Icc a b) :=
    continuousOn_const.div (hd _) (fun _ ht => (hpos ht i).ne')
  have hI (k : ℕ) : Integrable (smoothCost d k) μ :=
    (((hme _).mul (((hinv _).sub (hinv _)).sup continuousOn_const)).intervalIntegrable_of_Icc hab).1
  have hm (k : ℕ) := (hI k).aemeasurable.ennreal_ofReal
  have hn : ∀ᵐ t ∂μ, ∀ k, 0 ≤ smoothCost d k t := by
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioc a b) measurableSet_Ioc] with t ht k
    exact smoothCost_nonneg (fun i => (hpos (Ioc_subset_Icc_self ht) i).le) _
  have hf : (∫⁻ t, ∑' k, ENNReal.ofReal (smoothCost d k t) ∂μ) ≠ ∞ := by
    rw [lintegral_tsum hm]
    have he (k : ℕ) := ofReal_integral_eq_lintegral_ofReal (hI k) (hn.mono fun _ ht => ht k)
    simp_rw [← he]; exact hS.tsum_ofReal_ne_top
  have hpt : ∀ᵐ t ∂μ, Summable (fun k => smoothCost d k t) := by
    filter_upwards [hn,ae_lt_top' (AEMeasurable.tsum hm) hf] with t ht h
    simpa only [Real.coe_toNNReal _ (ht _)] using ENNReal.tsum_coe_ne_top_iff_summable_coe.mp h.ne
  let W := fun t => 1/d 0 t + ∑' k, smoothCost d k t
  have hsum : Integrable (fun t => ∑' k, smoothCost d k t) μ := by
    apply (integrable_toReal_of_lintegral_ne_top (AEMeasurable.tsum hm) hf).congr
    filter_upwards [hn,hpt] with t ht hs
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => ht k) hs,ENNReal.toReal_ofReal (tsum_nonneg (ht ·))]
  refine ⟨W,((hinv 0).intervalIntegrable_of_Icc hab).1.add hsum,?_⟩
  filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioc a b) measurableSet_Ioc, hn,hpt] with t ht hn' hs
  have ht' := Ioc_subset_Icc_self ht
  have hd' := hpos ht'
  have hW : 0 ≤ W t := add_nonneg (one_div_nonneg.mpr (hd' 0).le) (tsum_nonneg hn')
  refine ⟨hW,?_⟩
  intro j k hj
  have hsm := (smooth_ratio_bound hd' hj).trans (add_le_add_right (hs.sum_le_tsum (range k) (fun i _ => hn' i)) _)
  have hsm' : smoothEnergy d j t ≤ (2*j+W t)*d k t := (div_le_iff₀ (hd' k)).mp (by dsimp [W]; linarith only [hsm])
  have hEn : energy j t ≤ U*smoothEnergy d j t := by
    have h := sum_le_sum (s:=range j) (fun i _ => (hc t ht' i).1)
    rw [← mul_sum] at h; rw [energy_eq_sum,smoothEnergy]; nlinarith only [h,hU]
  apply (div_le_iff₀ (energyIncrement_pos k (ha.trans ht.1) (ht.2.trans hb))).mpr
  apply hEn.trans
  have h' := mul_le_mul_of_nonneg_left (hc t ht' k).2 (show 0 ≤ 2*j+W t by positivity)
  calc
    _ ≤ U*((2*j+W t)*(U*energyIncrement k t)) := mul_le_mul_of_nonneg_left (hsm'.trans h') hU₀.le
    _ = _ := by ring

end Favard
