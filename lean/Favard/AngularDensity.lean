import Favard.DensityIncrement
import Favard.RateLimit

/-! Unconditional strong convergence of the finite angular energy rates on
the slope band. The limit is the pointwise sum of successive increments
where that sum converges, which holds almost everywhere. -/
noncomputable section
open MeasureTheory Set Filter Topology
namespace Favard

theorem angular_density_convergence :
    IntegrableOn limitingRate (Ioc (1/2:ℝ) 1) ∧
    (∀ᵐ t ∂volume.restrict (Ioc (1/2:ℝ) 1), Tendsto (fun k => energyIncrement k t) atTop
      (𝓝 (limitingRate t))) ∧
    ∀ k : ℕ, (∫ t in Ioc (1/2:ℝ) 1, |energyIncrement k t - limitingRate t|) ≤
      (4*variationConstant)/(1-densityRatio)*densityRatio^k :=
  limitingRate_of_geometric_increment (mul_nonneg (by norm_num) variationConstant_pos.le)
    densityRatio_mem.1.le densityRatio_mem.2 slopeVariation_decay

theorem limitingRate_nonneg_ae : ∀ᵐ t ∂volume.restrict (Ioc (1/2:ℝ) 1),
    0 ≤ limitingRate t := by
  filter_upwards [ae_restrict_mem measurableSet_Ioc, angular_density_convergence.2.1] with t ht h
  exact ge_of_tendsto h (Eventually.of_forall (fun k => (energyIncrement_pos k ht.1 ht.2).le))

/-- The integrable offset and exponentially weighted remainder of the energy expansion. -/
theorem angular_density_expansion {σ : ℝ} (hσ : 0 ≤ σ) (hβ : σ < densityExponent) :
    IntegrableOn limitingRateOffset (Ioc (1/2:ℝ) 1) ∧
    IntegrableOn (limitingRateEnvelope ((4:ℝ)^σ)) (Ioc (1/2:ℝ) 1) ∧
    (∀ t, 0 ≤ limitingRateEnvelope ((4:ℝ)^σ) t) ∧
    ∀ᵐ t ∂volume.restrict (Ioc (1/2:ℝ) 1), ∀ n : ℕ,
      ((4:ℝ)^σ)^n * |energy n t - (1 + 2*(n:ℝ)*limitingRate t + limitingRateOffset t)| ≤
        limitingRateEnvelope ((4:ℝ)^σ) t := by
  apply limitingRate_energy_expansion (mul_nonneg (by norm_num) variationConstant_pos.le)
    densityRatio_mem.1.le densityRatio_mem.2 (Real.one_le_rpow (by norm_num) hσ) _ slopeVariation_decay
  unfold densityRatio
  rw [← Real.rpow_add (by norm_num : (0:ℝ) < 4)]
  exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)

end Favard
