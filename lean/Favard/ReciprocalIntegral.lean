import Favard.Reciprocal
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The first inequality in inverse-rate (2) on a compact interval in
the interior of the angular band. Positive limiting density and real
integrability both follow from the integral criterion. -/

noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal
namespace Favard

/-- Tonelli for the nonnegative costs, including real pointwise summability
and integrability of the spatial sum. -/
theorem recipCost_tonelli {a b : ℝ} (ha : 1/2 < a) (hab : a ≤ b) (hb : b ≤ 1)
    (hs : Summable fun k : ℕ => ∫ t in a..b, recipCost t k) :
    (∀ᵐ t ∂volume.restrict (Ioc a b), Summable (recipCost t)) ∧
    IntervalIntegrable (fun t => ∑' k, recipCost t k) volume a b ∧
    (∫ t in a..b, ∑' k, recipCost t k) = ∑' k, ∫ t in a..b, recipCost t k := by
  let μ := volume.restrict (Ioc a b)
  have hi (k : ℕ) : Integrable (fun t => recipCost t k) μ :=
    (intervalIntegrable_recipCost k ha hab hb).1
  have hs' : Summable fun k : ℕ => ∫ t, recipCost t k ∂μ := by
    simpa only [intervalIntegral.integral_of_le hab] using hs
  have hm (k : ℕ) : AEMeasurable (fun t => ENNReal.ofReal (recipCost t k)) μ :=
    (hi k).aemeasurable.ennreal_ofReal
  have hfinite : (∫⁻ t, ∑' k, ENNReal.ofReal (recipCost t k) ∂μ) ≠ ∞ := by
    rw [lintegral_tsum hm]
    have hc (k : ℕ) := ofReal_integral_eq_lintegral_ofReal (hi k)
      (ae_of_all μ fun t => recipCost_nonneg t k)
    simp_rw [← hc]
    exact hs'.tsum_ofReal_ne_top
  have hsPt : ∀ᵐ t ∂μ, Summable (recipCost t) := by
    filter_upwards [ae_lt_top' (AEMeasurable.tsum hm) hfinite] with t ht
    have hnn := ENNReal.tsum_coe_ne_top_iff_summable_coe.mp ht.ne
    simpa only [Real.coe_toNNReal _ (recipCost_nonneg t _)] using hnn
  have hsum : Integrable (fun t => ∑' k, recipCost t k) μ := by
    apply (integrable_toReal_of_lintegral_ne_top (AEMeasurable.tsum hm) hfinite).congr
    filter_upwards [hsPt] with t ht
    rw [← ENNReal.ofReal_tsum_of_nonneg (recipCost_nonneg t) ht,
      ENNReal.toReal_ofReal (tsum_nonneg (recipCost_nonneg t))]
  refine ⟨hsPt, (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2 hsum, ?_⟩
  simp only [intervalIntegral.integral_of_le hab]
  apply (integral_tsum_of_summable_integral_norm hi ?_).symm
  simpa only [Real.norm_of_nonneg (recipCost_nonneg _ _)] using hs'

/-- First inequality in inverse-rate (2), without assuming positivity of
the limiting density or integrability of the ratio. -/
theorem integral_energy_ratio_limit {a b : ℝ} (ha : 1/2 < a) (hab : a ≤ b) (hb : b ≤ 1)
    {D : ℝ → ℝ} (hmD : AEMeasurable D (volume.restrict (Ioc a b)))
    (hD : ∀ᵐ t ∂volume.restrict (Ioc a b),
      Tendsto (fun k => energyIncrement k t) atTop (𝓝 (D t)))
    (hs : Summable fun k : ℕ => ∫ t in a..b, recipCost t k) :
    (∀ᵐ t ∂volume.restrict (Ioc a b), 0 < D t) ∧ ∀ s : ℕ,
      IntervalIntegrable (fun t => energy s t / D t) volume a b ∧
      (∫ t in a..b, energy s t / D t) ≤
        2*s*(b-a) + (∫ t in a..b, 1 / tilt t) + ∑' k, ∫ t in a..b, recipCost t k := by
  obtain ⟨hpts, hsum, hTon⟩ := recipCost_tonelli ha hab hb hs
  have hpt : ∀ᵐ t ∂volume.restrict (Ioc a b), 0 < D t ∧ ∀ s : ℕ,
      energy s t / D t ≤ 1 / tilt t + 2*s + ∑' k, recipCost t k := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hpts, hD] with t ht hts htd
    exact energy_ratio_limit (ha.trans ht.1) (ht.2.trans hb) htd hts
  refine ⟨hpt.mono (fun _ h => h.1), ?_⟩
  intro s
  have htilt : IntervalIntegrable (fun t => 1 / tilt t) volume a b :=
    intervalIntegrable_recipTilt ha hab
  have hmaj := (htilt.add (intervalIntegrable_const (c := 2*(s:ℝ)))).add hsum
  have hme : AEStronglyMeasurable (fun t => energy s t / D t) (volume.restrict (Ioc a b)) :=
    (((continuousOn_energy s).mono (show Ioc a b ⊆ Icc (1/2:ℝ) 1 from
      fun _ h => ⟨(ha.trans h.1).le, h.2.trans hb⟩)).aestronglyMeasurable
      measurableSet_Ioc).aemeasurable.div hmD |>.aestronglyMeasurable
  have hi : IntegrableOn (fun t => energy s t / D t) (Ioc a b) := by
    apply hmaj.1.mono' hme
    filter_upwards [hpt] with t ht
    rw [Real.norm_of_nonneg (div_nonneg (zero_le_one.trans (energy_ge_one s t)) ht.1.le)]
    exact ht.2 s
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2 hi, ?_⟩
  have hle := integral_mono_ae hi hmaj.1 (hpt.mono fun _ ht => ht.2 s)
  rw [← intervalIntegral.integral_of_le hab, ← intervalIntegral.integral_of_le hab] at hle
  rw [intervalIntegral.integral_add (htilt.add intervalIntegrable_const) hsum,
    intervalIntegral.integral_add htilt intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul, hTon] at hle
  linarith only [hle]

end Favard
