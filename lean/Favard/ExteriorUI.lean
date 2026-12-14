import Favard.ExteriorUIType

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Favard

private theorem small_integral_on_band {a b : ℝ} {F : ℝ → ℝ}
    (hi : IntegrableOn F (Ioc a b)) (hnn : ∀ᵐ t ∂volume.restrict (Ioc a b), 0 ≤ F t)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ S : Set ℝ, MeasurableSet S → S ⊆ Ioc a b →
      volume.real S < δ → (∫ t in S,F t) ≤ ε := by
  let μ := volume.restrict (Ioc a b)
  have heq := ofReal_integral_eq_lintegral_ofReal hi hnn
  obtain ⟨d,hd,hd'⟩ := exists_pos_setLIntegral_lt_of_measure_lt
    (heq.symm.trans_ne ENNReal.ofReal_ne_top) (ENNReal.ofReal_pos.mpr hε).ne'
  let u := min d 1
  have hu : u ≠ ∞ := ne_top_of_le_ne_top (by simp) (min_le_right d 1)
  refine ⟨u.toReal,ENNReal.toReal_pos (lt_min hd (by norm_num)).ne' hu,?_⟩
  intro S hm hs hsmall
  have hv : volume S ≠ ∞ := ne_top_of_le_ne_top measure_Ioc_lt_top.ne (measure_mono hs)
  have hsm : μ S < d := by
    dsimp [μ]; rw [Measure.restrict_apply hm, inter_eq_left.mpr hs]
    exact ((ENNReal.toReal_lt_toReal hv hu).mp hsmall).trans_le (min_le_left _ _)
  have hbnd := hd' S hsm
  change (∫⁻ t in S, ENNReal.ofReal (F t) ∂(volume.restrict (Ioc a b))) < _ at hbnd
  rw [Measure.restrict_restrict hm, inter_eq_left.mpr hs] at hbnd
  have hnn' := hnn.filter_mono (ae_mono (Measure.restrict_mono_set volume hs))
  rw [← ofReal_integral_eq_lintegral_ofReal (hi.mono_set hs) hnn'] at hbnd
  exact ((ENNReal.ofReal_lt_ofReal_iff hε).mp hbnd).le

theorem exteriorUniformIntegral_of_rate {a b : ℝ} (ha : 1/2 < a) (hb : b ≤ 1)
    (hr : exteriorRateBound a b) : exteriorUniformIntegral a b := by
  obtain ⟨C,hC,W,hW,h⟩ := hr
  have hl := limiting_exterior_bound ha hb hC h
  obtain ⟨A,hA,herr⟩ := delay_error_of_localized localized_energy_law
  let K := 1920/Real.log 4+2/Real.log 2
  have hK : 0 < K := by dsimp [K]; positivity
  let F := fun t => 114688*((1+C+C*K)+C*W t)
  have hI : IntegrableOn F (Ioc a b) :=
    ((integrableOn_const (hs:=measure_Ioc_lt_top.ne)).add (hW.const_mul C)).const_mul _
  have hNN : ∀ᵐ t ∂volume.restrict (Ioc a b), 0 ≤ F t := by
    filter_upwards [h] with t ht
    dsimp [F]; positivity [ht.1]
  intro ε hε
  obtain ⟨δ,hδ,hsmall⟩ := small_integral_on_band hI hNN (half_pos hε)
  refine ⟨δ,hδ,?_⟩
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2,hlog.eventually_ge_atTop (max 1 (4*A/ε))] with n hn hL
  intro S hm hs hsize
  have hlog₁ : 1 ≤ Real.log n := (le_max_left _ _).trans hL
  have hlog₀ : 0 < Real.log n := zero_lt_one.trans_le hlog₁
  have hεlog := (div_le_iff₀ hε).mp ((le_max_right _ _).trans hL)
  let j := delayDepth n+1
  have hd : (j:ℝ) ≤ K*Real.log n := by simpa only [j,Nat.cast_add,Nat.cast_one] using delayDepth_bound hn
  obtain ⟨e,hei,hes,he⟩ := herr n hn
  have hsub : S ⊆ Ioc (1/2:ℝ) 1 := hs.trans (Ioc_subset_Ioc ha.le hb)
  have hg : ∀ᵐ t ∂volume.restrict S, (n:ℝ)*slopeLength n t ≤ Real.log n*F t+2*n*e t := by
    filter_upwards [h.filter_mono (ae_mono (Measure.restrict_mono_set volume hs)),
      hl.filter_mono (ae_mono (Measure.restrict_mono_set volume hs)),
      he.filter_mono (ae_mono (Measure.restrict_mono_set volume hsub)),
      ae_restrict_mem hm] with t hw hl' he' ht
    have hbase := stopping_with_error (by omega : 0<n) (by linarith [(hsub ht).1] : 0 ≤ t)
      (hsub ht).2 (show 0 ≤ 1+energy j t/limitingRate t by
        positivity [zero_le_one.trans (energy_ge_one j t),hl'.1]) he'.1 (he'.2 hl'.1)
    have hmon := mul_le_mul_of_nonneg_left hlog₁ (show 0 ≤ 1+C+C*W t by positivity [hw.1])
    dsimp [F]
    linarith only [hbase,mul_le_mul_of_nonneg_left (hl'.2 j) (by norm_num : (0:ℝ) ≤ 114688),
      mul_le_mul_of_nonneg_left hmon (by norm_num : (0:ℝ) ≤ 114688),
      mul_le_mul_of_nonneg_left hd (show 0 ≤ 114688*C by positivity)]
  have hlen : IntegrableOn (slopeLength n) S :=
    ((continuous_slopeLength n).integrableOn_Icc.mono_set (hs.trans Ioc_subset_Icc_self))
  have hbnd := integral_mono_ae (hlen.const_mul (n:ℝ))
    (((hI.mono_set hs).const_mul _).add ((hei.mono_set hsub).const_mul (2*n:ℝ))) hg
  simp only [Pi.add_apply] at hbnd
  rw [integral_add ((hI.mono_set hs).const_mul _) ((hei.mono_set hsub).const_mul _)] at hbnd
  simp only [integral_const_mul] at hbnd
  have he' := (mul_le_mul_of_nonneg_left (setIntegral_mono_set hei
    (he.mono (fun _ ht => ht.1)) hsub.eventuallySubset) (Nat.cast_nonneg n)).trans hes
  rw [div_mul_eq_mul_div,div_le_iff₀ hlog₀]
  linarith only [hbnd,he',mul_le_mul_of_nonneg_left (hsmall S hm hs hsize) hlog₀.le,hεlog]

end Favard
