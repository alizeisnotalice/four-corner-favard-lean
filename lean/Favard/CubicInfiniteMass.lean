import Favard.CubicInfinite
import Favard.CubicSpectrumCutoff
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Semicontinuity.Basic

/-! The finite weighted cubic Fourier estimate passes to the infinite projection law. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal Interval
namespace Favard

/-- The slope coordinate corresponding to the affine angular coefficient `z`. -/
def projectionLawFourierZ (z s : ℝ) : ℂ := projectionLawFourier (z/(1-z)) s

private theorem slope_z_ne_neg_one (z : ℝ) : z/(1-z) ≠ -1 := by
  by_cases hz : 1-z = 0
  · simp [hz]
  · intro h
    have := (div_eq_iff hz).mp h
    linarith

private theorem slope_z_inverse {z : ℝ} (hz : z < 1) :
    (z/(1-z))/(1+z/(1-z)) = z := by
  have hh : 1-z ≠ 0 := by linarith
  have he : 1+z/(1-z) = 1/(1-z) := by field_simp; ring
  rw [he]
  field_simp

theorem norm_projectionLawFourierZ_le_cubicProjection {z : ℝ} (h0 : 0 ≤ z) (h1 : z < 1)
    (b : ℕ) (s : ℝ) : ‖projectionLawFourierZ z s‖ ≤ cubicProjection b z s := by
  simpa only [projectionLawFourierZ, slope_z_inverse h1] using
    norm_projectionLawFourier_le_cubicProjection (div_nonneg h0 (by linarith : 0 ≤ 1-z)) b s

theorem tendsto_cubicProjection_norm_projectionLawFourierZ {z : ℝ} (h0 : 0 ≤ z) (h1 : z < 1)
    (s : ℝ) : Tendsto (fun b => cubicProjection b z s) atTop (𝓝 ‖projectionLawFourierZ z s‖) := by
  simpa only [projectionLawFourierZ, slope_z_inverse h1] using
    tendsto_cubicProjection_norm_projectionLawFourier (div_nonneg h0 (by linarith : 0 ≤ 1-z)) s

private theorem continuous_projectionLawFourierZ_frequency (z : ℝ) :
    Continuous (projectionLawFourierZ z) := by
  apply continuous_iff_continuousAt.mpr
  intro s
  exact ContinuousAt.comp (f := fun r : ℝ => (z/(1-z), r))
    (continuousAt_projectionLawFourier (slope_z_ne_neg_one z))
    (continuous_const.prodMk continuous_id).continuousAt

private theorem continuousAt_projectionLawFourierZ_angle {z s : ℝ} (hz : z ≠ 1) :
    ContinuousAt (fun u => projectionLawFourierZ u s) z := by
  have h : ContinuousAt (fun u : ℝ => (u/(1-u), s)) z := by
    have hD : (1:ℝ)-z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz)
    fun_prop (disch := exact hD)
  exact ContinuousAt.comp (f := fun u : ℝ => (u/(1-u), s))
    (continuousAt_projectionLawFourier (slope_z_ne_neg_one z)) h

/-- The extended integral preserves information about directions of infinite cubic mass. -/
def cubicInfiniteDensity (z s : ℝ) : ℝ := cubicWeight s*‖projectionLawFourierZ z s‖^3
def cubicInfiniteMass (z : ℝ) : ℝ≥0∞ := ∫⁻ s, ENNReal.ofReal (cubicInfiniteDensity z s)
def cubicAngularBand : Set ℝ := Icc (1/4) (3/4)

/-- The compact levels used to freeze the angular parameter in frequency estimates. -/
def cubicGoodSet (M : ℝ≥0∞) : Set ℝ := cubicAngularBand ∩ cubicInfiniteMass ⁻¹' Iic M

private theorem cubicWeight_nonneg (s : ℝ) : 0 ≤ cubicWeight s :=
  Real.rpow_nonneg (by positivity) _

theorem cubicInfiniteDensity_nonneg (z s : ℝ) : 0 ≤ cubicInfiniteDensity z s :=
  mul_nonneg (cubicWeight_nonneg s) (pow_nonneg (norm_nonneg _) _)

private theorem cubicInfiniteDensity_le_weight (z s : ℝ) : cubicInfiniteDensity z s ≤ cubicWeight s := by
  unfold cubicInfiniteDensity projectionLawFourierZ
  exact mul_le_of_le_one_right (cubicWeight_nonneg s)
    (pow_le_one₀ (norm_nonneg _) (norm_projectionLawFourier_le_one _ _))

theorem continuous_cubicInfiniteDensity (z : ℝ) : Continuous (cubicInfiniteDensity z) :=
  continuous_cubicWeight.mul ((continuous_projectionLawFourierZ_frequency z).norm.pow 3)

private theorem continuousAt_cubicInfiniteDensity_angle {z s : ℝ} (hz : z ≠ 1) :
    ContinuousAt (fun u => cubicInfiniteDensity u s) z :=
  continuousAt_const.mul ((continuousAt_projectionLawFourierZ_angle hz).norm.pow 3)

private theorem continuousOn_integral_cubicInfiniteDensity (r : ℝ) :
    ContinuousOn (fun z => ∫ s in -r..r, cubicInfiniteDensity z s) cubicAngularBand := by
  intro z hz
  apply intervalIntegral.continuousWithinAt_of_dominated_interval (F := cubicInfiniteDensity) (bound := cubicWeight)
  · exact Eventually.of_forall fun u => (continuous_cubicInfiniteDensity u).aestronglyMeasurable
  · apply Eventually.of_forall
    intro u
    exact ae_of_all _ fun s _ => (by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (cubicInfiniteDensity_nonneg u s)] using
        cubicInfiniteDensity_le_weight u s :
      ‖cubicInfiniteDensity u s‖ ≤ cubicWeight s)
  · exact continuous_cubicWeight.intervalIntegrable _ _
  · refine ae_of_all _ fun s _ => (continuousAt_cubicInfiniteDensity_angle ?_).continuousWithinAt
    exact ne_of_lt (hz.2.trans_lt (by norm_num))

private def cubicInfiniteTrunc (r z : ℝ) : ℝ≥0∞ :=
  ∫⁻ s in Ioc (-r) r, ENNReal.ofReal (cubicInfiniteDensity z s)

private theorem cubicInfiniteTrunc_eq {r : ℝ} (hr : 0 ≤ r) (z : ℝ) :
    cubicInfiniteTrunc r z = ENNReal.ofReal (∫ s in -r..r, cubicInfiniteDensity z s) := by
  have h : -r ≤ r := by linarith
  rw [cubicInfiniteTrunc, intervalIntegral.integral_of_le h, ofReal_integral_eq_lintegral_ofReal]
  · exact ((continuous_cubicInfiniteDensity z).intervalIntegrable _ _).1
  · exact ae_of_all _ (cubicInfiniteDensity_nonneg z)

private theorem continuousOn_cubicInfiniteTrunc {r : ℝ} (hr : 0 ≤ r) :
    ContinuousOn (cubicInfiniteTrunc r) cubicAngularBand := by
  rw [funext (cubicInfiniteTrunc_eq hr)]
  exact ENNReal.continuous_ofReal.comp_continuousOn (continuousOn_integral_cubicInfiniteDensity r)

private theorem cubicInfiniteMass_eq_iSup (z : ℝ) :
    cubicInfiniteMass z = ⨆ n : ℕ, cubicInfiniteTrunc n z := by
  have hU : (⋃ n : ℕ, Ioc (-(n:ℝ)) (n:ℝ)) = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨n, hn⟩ := exists_nat_gt |x|
    refine mem_iUnion.mpr ⟨n, ?_, ?_⟩
    · linarith [neg_abs_le x]
    · linarith [le_abs_self x]
  have hm : Monotone (fun n : ℕ => Ioc (-(n:ℝ)) (n:ℝ)) := by
    intro n m h
    exact Ioc_subset_Ioc (by exact_mod_cast (neg_le_neg (show (n:ℝ) ≤ m by exact_mod_cast h)))
      (by exact_mod_cast h)
  unfold cubicInfiniteMass cubicInfiniteTrunc
  rw [← setLIntegral_iUnion_of_directed _ hm.directed_le, hU, Measure.restrict_univ]

theorem lowerSemicontinuousOn_cubicInfiniteMass :
    LowerSemicontinuousOn cubicInfiniteMass cubicAngularBand := by
  rw [funext cubicInfiniteMass_eq_iSup]
  exact lowerSemicontinuousOn_iSup fun n =>
    (continuousOn_cubicInfiniteTrunc (Nat.cast_nonneg n)).lowerSemicontinuousOn

theorem isCompact_cubicGoodSet (M : ℝ≥0∞) : IsCompact (cubicGoodSet M) :=
  lowerSemicontinuousOn_cubicInfiniteMass.isCompact_inter_preimage_Iic isCompact_Icc M

private theorem aeMeasurable_cubicInfiniteTrunc (n : ℕ) :
    AEMeasurable (cubicInfiniteTrunc n) (volume.restrict (Ioc (1/4:ℝ) (3/4))) :=
  ((continuousOn_cubicInfiniteTrunc (Nat.cast_nonneg n)).mono Ioc_subset_Icc_self).aemeasurable
    measurableSet_Ioc

private theorem aemeasurable_cubicInfiniteMass :
    AEMeasurable cubicInfiniteMass (volume.restrict (Ioc (1/4:ℝ) (3/4))) := by
  rw [funext cubicInfiniteMass_eq_iSup]
  exact AEMeasurable.iSup aeMeasurable_cubicInfiniteTrunc

private theorem bound_finite_lintegral (b : ℕ) :
    (∫⁻ z in Ioc (1/4:ℝ) (3/4), ∫⁻ s in Ioc (-cubicCutoff b) (cubicCutoff b),
      ENNReal.ofReal (cubicIntegrand b z s)) ≤ ENNReal.ofReal cubicSpectrumConstant := by
  let R := cubicCutoff b
  have hR : 0 ≤ R := by dsimp [R, cubicCutoff]; positivity
  have hr : -R ≤ R := by linarith
  have hz : (1/4:ℝ) ≤ 3/4 := by norm_num
  have hi : IntegrableOn (cubicIntegrand b).uncurry (Ioc (1/4:ℝ) (3/4) ×ˢ Ioc (-R) R) :=
    ((cubicIntegrand_continuous b).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hi
  have hif (z : ℝ) : IntegrableOn (cubicIntegrand b z) (Ioc (-R) R) :=
    ((cubicIntegrand_continuous b).comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _ |>.1
  have hinner (z : ℝ) :
      (∫⁻ s in Ioc (-R) R, ENNReal.ofReal (cubicIntegrand b z s)) =
        ENNReal.ofReal (∫ s in Ioc (-R) R, cubicIntegrand b z s) :=
    (ofReal_integral_eq_lintegral_ofReal (hif z) (ae_of_all _ (cubicIntegrand_nonneg b z))).symm
  rw [funext hinner]
  have houter : Integrable (fun z => ∫ s in Ioc (-R) R, cubicIntegrand b z s)
      (volume.restrict (Ioc (1/4:ℝ) (3/4))) := hi.integral_prod_left
  rw [← ofReal_integral_eq_lintegral_ofReal houter
    (ae_of_all _ fun z => integral_nonneg (cubicIntegrand_nonneg b z))]
  apply ENNReal.ofReal_le_ofReal
  simpa only [cubicIntegrand, intervalIntegral.integral_of_le hz, intervalIntegral.integral_of_le hr, R]
    using cubicSpectrum_finite b

private theorem tendsto_cubicCutoff : Tendsto cubicCutoff atTop atTop := by
  unfold cubicCutoff
  exact Tendsto.const_mul_atTop (by norm_num)
    ((tendsto_rpow_atTop_of_base_gt_one 4 (by norm_num)).comp
      (Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop))

/-- The uniform finite-cutoff integral bounds the whole-line infinite-law integral. -/
theorem cubicSpectrum_infinite_lintegral :
    (∫⁻ z in Ioc (1/4:ℝ) (3/4), cubicInfiniteMass z) ≤ ENNReal.ofReal cubicSpectrumConstant := by
  have hmono : Monotone (fun n : ℕ => cubicInfiniteTrunc n) := by
    intro n m h z
    exact lintegral_mono_set (Ioc_subset_Ioc (neg_le_neg (by exact_mod_cast h))
      (by exact_mod_cast h))
  rw [funext cubicInfiniteMass_eq_iSup]
  rw [lintegral_iSup' aeMeasurable_cubicInfiniteTrunc (ae_of_all _ fun z n m h => hmono h z)]
  apply iSup_le
  intro n
  obtain ⟨b, hb⟩ := (tendsto_atTop_atTop.mp tendsto_cubicCutoff (n:ℝ))
  have hn := hb b le_rfl
  refine (lintegral_mono_ae ?_).trans (bound_finite_lintegral b)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
  refine (lintegral_mono (fun s => ENNReal.ofReal_le_ofReal ?_)).trans
    (lintegral_mono_set (Ioc_subset_Ioc (neg_le_neg hn) hn))
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (norm_projectionLawFourierZ_le_cubicProjection
      (by linarith [hz.1]) (by linarith [hz.2]) b s) 3) (cubicWeight_nonneg s)

/-- The infinite-law cubic mass is finite for almost every point of the closed basic band. -/
theorem ae_cubicInfiniteMass_lt_top :
    ∀ᵐ z ∂volume.restrict cubicAngularBand, cubicInfiniteMass z < ∞ := by
  rw [cubicAngularBand, ← Measure.restrict_congr_set (Ioc_ae_eq_Icc (μ := volume))]
  exact ae_lt_top' aemeasurable_cubicInfiniteMass
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top cubicSpectrum_infinite_lintegral)

theorem integrable_cubicInfiniteDensity_of_lt_top {z : ℝ} (hz : cubicInfiniteMass z < ∞) :
    Integrable (cubicInfiniteDensity z) :=
  ⟨(continuous_cubicInfiniteDensity z).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ (cubicInfiniteDensity_nonneg z))).mpr hz⟩

theorem integral_cubicInfiniteDensity_le_of_mem_goodSet {M : ℝ≥0∞} (hM : M < ∞)
    {z : ℝ} (hz : z ∈ cubicGoodSet M) :
    (∫ s, cubicInfiniteDensity z s) ≤ M.toReal := by
  have hz' : cubicInfiniteMass z ≤ M := hz.2
  have hI := integrable_cubicInfiniteDensity_of_lt_top (hz'.trans_lt hM)
  have hn := ae_of_all (volume : Measure ℝ) (cubicInfiniteDensity_nonneg z)
  rw [← ENNReal.toReal_ofReal (integral_nonneg (cubicInfiniteDensity_nonneg z)),
    ofReal_integral_eq_lintegral_ofReal hI hn]
  exact ENNReal.toReal_mono hM.ne hz'

/-- Quantitative exhaustion of the angular band by the compact sublevels. -/
theorem measure_cubicGoodSet_compl_le {M : ℝ≥0∞} (h0 : M ≠ 0) (ht : M ≠ ∞) :
    volume (cubicAngularBand \ cubicGoodSet M) ≤ ENNReal.ofReal cubicSpectrumConstant / M := by
  let μ : Measure ℝ := volume.restrict cubicAngularBand
  have he : volume.restrict (Ioc (1/4:ℝ) (3/4)) = μ :=
    Measure.restrict_congr_set Ioc_ae_eq_Icc
  have hm : AEMeasurable cubicInfiniteMass μ := he ▸ aemeasurable_cubicInfiniteMass
  have hB : (∫⁻ z, cubicInfiniteMass z ∂μ) ≤ ENNReal.ofReal cubicSpectrumConstant := by
    rw [← he]
    exact cubicSpectrum_infinite_lintegral
  have hdiff : MeasurableSet (cubicAngularBand \ cubicGoodSet M) :=
    measurableSet_Icc.diff (isCompact_cubicGoodSet M).measurableSet
  have hsubset : cubicAngularBand \ cubicGoodSet M ⊆ { z | M ≤ cubicInfiniteMass z } := by
    intro z hz
    change M ≤ cubicInfiniteMass z
    exact (lt_of_not_ge (fun hle : cubicInfiniteMass z ≤ M => hz.2 ⟨hz.1, hle⟩)).le
  calc
    volume (cubicAngularBand \ cubicGoodSet M) = μ (cubicAngularBand \ cubicGoodSet M) := by
      change _ = (volume.restrict cubicAngularBand) _
      rw [Measure.restrict_apply hdiff, inter_eq_left.mpr sdiff_subset]
    _ ≤ μ { z | M ≤ cubicInfiniteMass z } := measure_mono hsubset
    _ ≤ _ := (meas_ge_le_lintegral_div hm h0 ht).trans (by gcongr)

theorem exists_cubicGoodSet_compl_lt {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ M : ℝ≥0∞, M < ∞ ∧ volume (cubicAngularBand \ cubicGoodSet M) < ε := by
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal cubicSpectrumConstant / (n:ℝ≥0∞))
      atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using
      ENNReal.Tendsto.const_mul (a := ENNReal.ofReal cubicSpectrumConstant)
        ENNReal.tendsto_inv_nat_nhds_zero (Or.inr ENNReal.ofReal_ne_top)
  obtain ⟨n, hnpos, hn⟩ := ((eventually_ge_atTop (1:ℕ)).and
    (hlim.eventually (gt_mem_nhds hε))).exists
  have hn0 : (n:ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hnpos)
  have hnt := ENNReal.natCast_ne_top n
  exact ⟨n, lt_top_iff_ne_top.mpr hnt, (measure_cubicGoodSet_compl_le hn0 hnt).trans_lt hn⟩

end Favard
