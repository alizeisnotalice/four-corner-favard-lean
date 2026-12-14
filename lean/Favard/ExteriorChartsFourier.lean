import Favard.ExteriorCharts
import Favard.ExteriorChartsInitial
import Favard.CubicInfiniteMass

/-! Applying the chart reduction on compact levels of the weighted cubic
Fourier mass of the actual infinite projected law. -/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Favard
open TriplePatterns

/-- The good z levels cut to the interval corresponding to slopes 1/2 through 1. -/
def exteriorFourierLevel (k : ℕ) : Set ℝ := Icc (1/3:ℝ) (1/2) ∩ cubicGoodSet k

theorem isCompact_exteriorFourierLevel (k : ℕ) : IsCompact (exteriorFourierLevel k) :=
  isCompact_Icc.inter_right (isCompact_cubicGoodSet _).isClosed

theorem exteriorFourierLevel_mem {k : ℕ} {z : ℝ} (hz : z ∈ exteriorFourierLevel k) :
    Integrable (cubicInfiniteDensity z) ∧ (∫ s, cubicInfiniteDensity z s) ≤ k := by
  exact ⟨integrable_cubicInfiniteDensity_of_lt_top
    ((show cubicInfiniteMass z ≤ (k:ℝ≥0∞) from hz.2.2).trans_lt (by finiteness)),
    by simpa using (integral_cubicInfiniteDensity_le_of_mem_goodSet
      (show (k:ℝ≥0∞) < ⊤ by finiteness) hz.2)⟩

/-- Only finite levels of the actual Fourier mass are required. -/
theorem exteriorFourierLevel_exhausts :
    Tendsto (fun k : ℕ => volume.real (Icc (1/3:ℝ) (1/2) \ exteriorFourierLevel k))
      atTop (𝓝 0) := by
  let V := Icc (1/3:ℝ) (1/2)
  let E (k : ℕ) := V \ exteriorFourierLevel k
  have hV : V ⊆ cubicAngularBand := Icc_subset_Icc (by norm_num) (by norm_num)
  have hE (k : ℕ) : MeasurableSet (E k) :=
    measurableSet_Icc.diff (isCompact_exteriorFourierLevel k).measurableSet
  have hmono : Antitone E := by
    intro i j hij x hx
    exact ⟨hx.1,fun hi => hx.2 ⟨hi.1,hi.2.1,(show cubicInfiniteMass x ≤ (i:ℝ≥0∞) from hi.2.2).trans
      (by exact_mod_cast hij)⟩⟩
  have hnull : volume (⋂ k, E k) = 0 := by
    apply (measure_eq_zero_iff_ae_notMem).mpr
    have hf := (ae_restrict_iff' (show MeasurableSet cubicAngularBand from measurableSet_Icc)).mp ae_cubicInfiniteMass_lt_top
    filter_upwards [hf] with z hz h
    have h' := mem_iInter.mp h
    have hzV := (h' 0).1
    obtain ⟨k,hk⟩ := exists_nat_ge (cubicInfiniteMass z).toReal
    have hmass := (ENNReal.ofReal_le_ofReal hk)
    simp only [ENNReal.ofReal_toReal (hz (hV hzV)).ne,ENNReal.ofReal_natCast] at hmass
    exact (h' k).2 ⟨hzV,hV hzV,hmass⟩
  have hfin : volume (E 0) ≠ ⊤ := measure_ne_top_of_subset sdiff_subset measure_Icc_lt_top.ne
  have hlim := tendsto_measure_iInter_atTop (μ:=volume) (fun j => (hE j).nullMeasurableSet) hmono ⟨0,hfin⟩
  rw [hnull] at hlim
  simpa only [ENNReal.toReal_zero,Measure.real,Function.comp_def] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim

/-- The remaining smoothing estimate on actual finite mass levels. Its constant
may depend on k but is uniform over both split depths. -/
def exteriorFourierChartBound : Prop :=
  ∀ k : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ j s : ℕ, normalizedChart (exteriorFourierLevel k) j s ≤ B

/-- The scalar smoothing bound can start after any finite terminal depth
depending on the Fourier mass level. The low-depth bound is uniform in j. -/
theorem exteriorFourierChartBound_of_eventual
    (h : ∀ k : ℕ, ∃ B : ℝ, ∀ᶠ s : ℕ in atTop, ∀ j : ℕ,
      normalizedChart (exteriorFourierLevel k) j s ≤ B) : exteriorFourierChartBound := by
  intro k
  obtain ⟨B,hB⟩ := h k
  obtain ⟨M,hM⟩ := eventually_atTop.mp hB
  refine ⟨max B (4^M/64),le_trans (by positivity) (le_max_right _ _),?_⟩
  intro j s
  by_cases hs : M ≤ s
  · exact (hM s hs j).trans (le_max_left _ _)
  · refine (normalizedChart_initial_bound _ _ _).trans (le_trans ?_ (le_max_right _ _))
    exact div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (by norm_num)

theorem compactChartExhaustion_of_fourier_levels (h : exteriorFourierChartBound) : compactChartExhaustion := by
  intro η hη
  obtain ⟨k,hk⟩ := (exteriorFourierLevel_exhausts.eventually_lt_const hη).exists
  exact ⟨exteriorFourierLevel k,isCompact_exteriorFourierLevel k,inter_subset_left,hk,h k⟩

theorem exteriorVanishing_of_rate_fourierCharts
    (hr : ∀ a : ℝ, 1/2 < a → a < 1 → exteriorRateBound a 1) (h : exteriorFourierChartBound) :
    exteriorVanishing := exteriorVanishing_of_rate_cubic hr (fun _ ha _ =>
      exteriorCubicExhaustion_of_charts (compactChartExhaustion_of_fourier_levels h) ha.le le_rfl)

end Favard
