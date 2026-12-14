import Favard.RateContinuity
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Absolute summability of the directional increments and the limiting energy rate. -/

noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal
namespace Favard

/-- The explicit telescoping series for the limiting directional second-moment rate. -/
def limitingRate (t : ℝ) : ℝ := energyIncrement 0 t +
  ∑' k : ℕ, (energyIncrement (k+1) t - energyIncrement k t)

private theorem tonelli_nonneg_series {μ : Measure ℝ} {f : ℕ → ℝ → ℝ}
    (h₀ : ∀ i x, 0 ≤ f i x) (hi : ∀ i, Integrable (f i) μ)
    (hs : Summable fun i => ∫ t, f i t ∂μ) :
    (∀ᵐ t ∂μ, Summable (fun i => f i t)) ∧ Integrable (fun t => ∑' i, f i t) μ ∧
      (∫ t, ∑' i, f i t ∂μ) = ∑' i, ∫ t, f i t ∂μ := by
  have hm (i : ℕ) : AEMeasurable (fun t => ENNReal.ofReal (f i t)) μ := (hi i).aemeasurable.ennreal_ofReal
  have hf : (∫⁻ t, ∑' i, ENNReal.ofReal (f i t) ∂μ) ≠ ∞ := by
    rw [lintegral_tsum hm]
    have hterm (i : ℕ) := ofReal_integral_eq_lintegral_ofReal (hi i) (ae_of_all μ (h₀ i))
    simp_rw [← hterm]; exact hs.tsum_ofReal_ne_top
  have hp : ∀ᵐ t ∂μ, Summable (fun i => f i t) := by
    filter_upwards [ae_lt_top' (AEMeasurable.tsum hm) hf] with t ht
    simpa only [Real.coe_toNNReal _ (h₀ _ _)] using ENNReal.tsum_coe_ne_top_iff_summable_coe.mp ht.ne
  refine ⟨hp, ?_, ?_⟩
  · apply (integrable_toReal_of_lintegral_ne_top (AEMeasurable.tsum hm) hf).congr
    filter_upwards [hp] with t ht
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => h₀ i t) ht, ENNReal.toReal_ofReal (tsum_nonneg (fun i => h₀ i t))]
  · apply (integral_tsum_of_summable_integral_norm hi ?_).symm
    simpa only [Real.norm_of_nonneg (h₀ _ _)] using hs

private theorem integrable_band_rate (n : ℕ) : IntegrableOn (energyIncrement n) (Ioc (1/2:ℝ) 1) :=
  ((continuousOn_energyIncrement n).intervalIntegrable_of_Icc (by norm_num)).1

set_option maxHeartbeats 800000 in
/-- Exponential decay of the spatial integral of each successive difference gives an integrable
limit, almost-everywhere convergence and the explicit geometric-tail estimate in `L¹`. -/
theorem limitingRate_of_geometric_increment {C ρ : ℝ} (_hC : 0 ≤ C) (hρ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hstep : ∀ k : ℕ, (∫ t in Ioc (1/2:ℝ) 1, |energyIncrement (k+1) t - energyIncrement k t|) ≤ C * ρ^k) :
    IntegrableOn limitingRate (Ioc (1/2:ℝ) 1) ∧
    (∀ᵐ t ∂volume.restrict (Ioc (1/2:ℝ) 1), Tendsto (fun k => energyIncrement k t) atTop (𝓝 (limitingRate t))) ∧
    ∀ k : ℕ, (∫ t in Ioc (1/2:ℝ) 1, |energyIncrement k t - limitingRate t|) ≤ C/(1-ρ)*ρ^k := by
  let μ := volume.restrict (Ioc (1/2:ℝ) 1)
  let d (n : ℕ) (t : ℝ) := energyIncrement (n+1) t - energyIncrement n t
  have hi (n : ℕ) : Integrable (fun t => |d n t|) μ := ((integrable_band_rate (n+1)).sub (integrable_band_rate n)).abs
  have hg := summable_geometric_of_lt_one hρ hρ₁
  have hs : Summable (fun n => ∫ t, |d n t| ∂μ) :=
    .of_nonneg_of_le (fun _ => integral_nonneg fun _ => abs_nonneg _) hstep (hg.mul_left C)
  have hTon (k : ℕ) := tonelli_nonneg_series (μ := μ) (f := fun n t => |d (n+k) t|)
    (fun _ _ => abs_nonneg _) (fun n => hi _) ((summable_nat_add_iff k).mpr hs)
  have hp : ∀ᵐ t ∂μ, Summable (fun n => ‖d n t‖) := by
    simpa only [Nat.add_zero, Real.norm_eq_abs] using (hTon 0).1
  have hlim : ∀ᵐ t ∂μ, Tendsto (fun k => energyIncrement k t) atTop (𝓝 (limitingRate t)) := by
    filter_upwards [hp] with t ht
    have hx := ht.of_norm.hasSum.tendsto_sum_nat
    have he (k : ℕ) : energyIncrement 0 t + ∑ i ∈ Finset.range k, d i t = energyIncrement k t := by
      rw [show (∑ i ∈ Finset.range k, d i t) = _ from Finset.sum_range_sub (fun i => energyIncrement i t) k]
      ring
    simpa only [he, limitingRate, d] using hx.const_add (energyIncrement 0 t)
  have hm : AEStronglyMeasurable limitingRate μ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun k => (integrable_band_rate k).1) hlim
  have hbound (k : ℕ) : ∀ᵐ t ∂μ, |energyIncrement k t - limitingRate t| ≤ ∑' n, |d (n+k) t| := by
    filter_upwards [hp] with t ht
    have hsplit := ht.of_norm.sum_add_tsum_nat_add k
    have hpartial : (∑ i ∈ Finset.range k, d i t) = energyIncrement k t - energyIncrement 0 t :=
      Finset.sum_range_sub (fun i => energyIncrement i t) k
    rw [hpartial] at hsplit
    have he : limitingRate t - energyIncrement k t = ∑' n, d (n+k) t := by
      change energyIncrement 0 t + (∑' n, d n t) - energyIncrement k t = _; linarith
    rw [abs_sub_comm, he]
    have hsTail : Summable (fun n => ‖d (n+k) t‖) := (summable_nat_add_iff (f := fun n => ‖d n t‖) k).mpr ht
    exact norm_tsum_le_tsum_norm hsTail
  have hdiff (k : ℕ) : Integrable (fun t => |energyIncrement k t - limitingRate t|) μ := by
    apply (hTon k).2.1.mono' (((integrable_band_rate k).1.sub hm).norm)
    simpa only [Pi.sub_apply, Real.norm_eq_abs, abs_abs] using hbound k
  have hD : Integrable limitingRate μ := by
    have hsub : Integrable (fun t => energyIncrement 0 t - limitingRate t) μ :=
      (integrable_norm_iff ((integrable_band_rate 0).1.sub hm)).mp (hdiff 0)
    exact ((integrable_band_rate 0).sub hsub).congr (ae_of_all _ (fun t => sub_sub_cancel _ _))
  refine ⟨hD, hlim, fun k => ?_⟩
  calc
    _ ≤ ∫ t, ∑' n, |d (n+k) t| ∂μ := integral_mono_ae (hdiff k) (hTon k).2.1 (hbound k)
    _ = ∑' n, ∫ t, |d (n+k) t| ∂μ := (hTon k).2.2
    _ ≤ ∑' n : ℕ, C * ρ^(n+k) := ((summable_nat_add_iff k).mpr hs).tsum_mono
      ((summable_nat_add_iff k).mpr (hg.mul_left C)) (fun n => hstep (n+k))
    _ = C/(1-ρ)*ρ^k := by simp only [pow_add, ← mul_assoc, tsum_mul_right, tsum_mul_left,
      tsum_geometric_of_lt_one hρ hρ₁, div_eq_mul_inv]

/-- The summable correction to the linear growth of the second moment. -/
def limitingRateOffset (t : ℝ) : ℝ :=
  2 * ∑' n : ℕ, (energyIncrement n t - limitingRate t)

/-- An integrable amplitude controlling all errors simultaneously, for each admissible
exponential weight `w`. -/
def limitingRateEnvelope (w t : ℝ) : ℝ :=
  2 * ∑' n : ℕ, w^n * |energyIncrement n t - limitingRate t|

/-- The almost-everywhere energy expansion with an integrable offset and a uniform-in-`n`
weighted remainder, corresponding to angle-density (2). -/
theorem limitingRate_energy_expansion {C ρ w : ℝ} (hC : 0 ≤ C) (hρ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hw : 1 ≤ w) (hwρ : w*ρ < 1)
    (hstep : ∀ k : ℕ, (∫ t in Ioc (1/2:ℝ) 1, |energyIncrement (k+1) t - energyIncrement k t|) ≤ C * ρ^k) :
    IntegrableOn limitingRateOffset (Ioc (1/2:ℝ) 1) ∧
    IntegrableOn (limitingRateEnvelope w) (Ioc (1/2:ℝ) 1) ∧ (∀ t, 0 ≤ limitingRateEnvelope w t) ∧
    ∀ᵐ t ∂volume.restrict (Ioc (1/2:ℝ) 1), ∀ n : ℕ,
      w^n * |energy n t - (1 + 2*(n:ℝ)*limitingRate t + limitingRateOffset t)| ≤ limitingRateEnvelope w t := by
  let μ := volume.restrict (Ioc (1/2:ℝ) 1)
  let e (k : ℕ) (t : ℝ) := energyIncrement k t - limitingRate t
  let g (k : ℕ) (t : ℝ) := w^k * |e k t|
  have hw₀ : 0 ≤ w := zero_le_one.trans hw
  have hg₀ (n : ℕ) (t : ℝ) : 0 ≤ g n t := mul_nonneg (pow_nonneg hw₀ _) (abs_nonneg _)
  obtain ⟨hD, _, he⟩ := limitingRate_of_geometric_increment hC hρ hρ₁ hstep
  have hi (n : ℕ) : Integrable (e n) μ := (integrable_band_rate n).sub hD
  have hgi (n : ℕ) : Integrable (g n) μ := (hi n).abs.const_mul _
  have hgS : Summable (fun n => ∫ t, g n t ∂μ) := by
    apply Summable.of_nonneg_of_le (fun n => integral_nonneg (hg₀ n)) _
      ((summable_geometric_of_lt_one (mul_nonneg hw₀ hρ) hwρ).mul_left (C/(1-ρ)))
    intro n
    calc
      _ = w^n * ∫ t, |e n t| ∂μ := integral_const_mul _ _
      _ ≤ w^n * (C/(1-ρ)*ρ^n) := mul_le_mul_of_nonneg_left (he n) (pow_nonneg hw₀ n)
      _ = _ := by rw [mul_pow]; ring
  obtain ⟨hgp, hgs, _⟩ := tonelli_nonneg_series hg₀ hgi hgS
  have he_le (n : ℕ) (t : ℝ) : ‖e n t‖ ≤ g n t :=
    le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ hw)
  have hep : ∀ᵐ t ∂μ, Summable (fun n => ‖e n t‖) :=
    hgp.mono fun t ht => ht.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => he_le n t)
  have hem : AEStronglyMeasurable (fun t => ∑' n, e n t) μ := by
    apply aestronglyMeasurable_of_tendsto_ae (ι := ℕ) atTop
      (f := fun n t => ∑ i ∈ Finset.range n, e i t)
    · intro n; exact (integrable_finsetSum _ fun i _ => hi i).1
    · exact hep.mono fun t ht => ht.of_norm.hasSum.tendsto_sum_nat
  have hei : Integrable (fun t => ∑' n, e n t) μ := by
    apply hgs.mono' hem
    filter_upwards [hep, hgp] with t ht htg
    exact (norm_tsum_le_tsum_norm ht).trans (ht.tsum_mono htg (fun i => he_le i t))
  refine ⟨hei.const_mul 2, hgs.const_mul 2, (fun t => mul_nonneg (by norm_num) (tsum_nonneg (fun n => hg₀ n t))), ?_⟩
  filter_upwards [hep, hgp] with t ht htg
  intro n
  have htail := ht.of_norm.sum_add_tsum_nat_add n
  have hsum : (∑ i ∈ Finset.range n, e i t) =
      (∑ i ∈ Finset.range n, energyIncrement i t) - (n:ℝ)*limitingRate t := by
    simp only [e, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hsum] at htail
  have her : energy n t - (1 + 2*(n:ℝ)*limitingRate t + limitingRateOffset t) =
      -(2 * ∑' i, e (i+n) t) := by
    rw [energy_eq_sum]; change _ - (1 + _ + 2*(∑' i, e i t)) = _; linarith only [htail]
  have hst : Summable (fun i => ‖e (i+n) t‖) := (summable_nat_add_iff (f := fun i => ‖e i t‖) n).mpr ht
  have hsg : Summable (fun i => g (i+n) t) := (summable_nat_add_iff (f := fun i => g i t) n).mpr htg
  have hco (i : ℕ) : w^n * ‖e (i+n) t‖ ≤ g (i+n) t := by
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hw (Nat.le_add_left n i)) (norm_nonneg _)
  have hbound : w^n * |∑' i, e (i+n) t| ≤ ∑' i, g i t := calc
    _ ≤ w^n * ∑' i, ‖e (i+n) t‖ := mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hst) (pow_nonneg hw₀ _)
    _ = ∑' i, w^n * ‖e (i+n) t‖ := tsum_mul_left.symm
    _ ≤ ∑' i, g (i+n) t := (hst.mul_left _).tsum_mono hsg hco
    _ ≤ ∑' i, g i t := by
      have hge := htg.sum_add_tsum_nat_add n
      linarith only [hge, Finset.sum_nonneg (s := Finset.range n) (fun i _ => hg₀ i t)]
  rw [her, abs_neg, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  change w^n * (2 * _) ≤ 2 * ∑' i, g i t
  linarith only [mul_le_mul_of_nonneg_left hbound (by norm_num : (0:ℝ) ≤ 2),
    show w^n * (2*|∑' i, e (i+n) t|) = 2*(w^n*|∑' i, e (i+n) t|) by ring]

end Favard
