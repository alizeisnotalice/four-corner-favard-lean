import Favard.RelativeSpatialSobolev
import Favard.RelativeDeriv
import Favard.RelativeBins

/-! Spatial and first-parameter-derivative energies on actual angular bins. -/
noncomputable section
open MeasureTheory Set Filter Finset
open scoped NNReal Topology
namespace Favard

theorem relativeActive_card_le {m : ℕ} {I : Set ℝ} {z ε : ℝ}
    (hz : z ∈ Set.Icc (1/3:ℝ) (1/2)) (hε : 0 < ε) (hx : |3-6*z| ≤ 1-ε)
    (hdiam : ∀ w ∈ I, |w-z| ≤ kernelScale m/32) :
    kernelScale m*(relativeActive m I).card ≤ 4*(384+1/ε)*triangleKernel m z := by
  classical
  have h := relativeBinActiveMass_le m hz hε hx
  rw [relativePrefixMass_eq_card] at h
  refine le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card ?_)) (kernelScale_pos m).le) h
  intro w hw
  obtain ⟨v,hv,hv'⟩ := (mem_filter.mp hw).2
  exact mem_filter.mpr ⟨mem_univ _, v,hdiam _ hv,by
    simpa only [relativeTerminal_moving_eq_div, relativeArgument] using hv'⟩

/-- Fixed spatial coordinate followed by the angular parameter, for Fubini. -/
def relativeSpaceEnergy (e : Bool) (b : ℕ) (u z : ℝ) : ℝ :=
  if e then deriv (fun w => relativeTail b w u) z ^2 else relativeTail b z u ^2

theorem relativeSpaceEnergy_nonneg (e : Bool) (b : ℕ) (u z : ℝ) :
    0 ≤ relativeSpaceEnergy e b u z := by cases e <;> exact sq_nonneg _

theorem relativeTail_param_lip (b : ℕ) : ∃ K : ℝ≥0, ∀ u, LipschitzWith K (fun z => relativeTail b z u) := by
  obtain ⟨K,hK⟩ := frozenTailDiff_param_lip b
  refine ⟨K, fun u => LipschitzWith.of_dist_le_mul fun v w => ?_⟩
  simpa only [relativeTail, frozenTailDiff, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real]
    using (hK u).dist_le_mul v w

theorem measurable_relativeSpaceEnergy (e : Bool) (b : ℕ) :
    Measurable (Function.uncurry (relativeSpaceEnergy e b)) := by
  have h : Continuous (Function.uncurry (fun u z => relativeTail b z u)) :=
    by unfold Function.uncurry relativeTail frozenTail scaledTent tent; fun_prop
  cases e
  · exact h.measurable.pow_const 2
  · exact (measurable_deriv_with_param h).pow_const 2

theorem relativeSpaceEnergy_off (e : Bool) (b : ℕ) {z u : ℝ} (hz : z ∈ Set.Ioo 0 1) (hu : 1 ≤ |u|) :
    relativeSpaceEnergy e b u z = 0 := by
  have h (w : ℝ) (hw : w ∈ Set.Ioo 0 1) : relativeTail b w u = 0 := by
    simp [relativeTail,frozenTail_zero_of_one_le_abs _ (Ioo_subset_Icc_self hw) hu]
  cases e
  · simp [relativeSpaceEnergy, h z hz]
  · have he : (fun w => relativeTail b w u) =ᶠ[𝓝 z] (fun _ => 0) :=
      Filter.mem_of_superset (isOpen_Ioo.mem_nhds hz) (fun w hw => h w hw)
    simp [relativeSpaceEnergy, he.deriv_eq]

theorem integrable_relativeSpaceEnergy (e : Bool) (b : ℕ) {c d : ℝ} (hc : 0 < c) (hd : d < 1) :
    Integrable (Function.uncurry (relativeSpaceEnergy e b)) (volume.prod (volume.restrict (Set.Icc c d))) := by
  let J := Set.Icc c d
  let S := Set.Icc (-1:ℝ) 1
  have hB : ∃ B : ℝ, ∀ u ∈ S, ∀ z ∈ J, ‖relativeSpaceEnergy e b u z‖ ≤ B := by
    cases e
    · obtain ⟨B,hB⟩ := (isCompact_Icc.prod isCompact_Icc :
        IsCompact (S ×ˢ J)).exists_bound_of_continuousOn (((relativeTail_continuous b).comp continuous_swap).pow 2).continuousOn
      exact ⟨B,fun u hu z hz => hB (u,z) ⟨hu,hz⟩⟩
    · obtain ⟨K,hK⟩ := relativeTail_param_lip b
      refine ⟨(K:ℝ)^2,fun u _ z _ => ?_⟩
      simpa only [relativeSpaceEnergy, ite_true, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (deriv (fun w => relativeTail b w u) z)), sq_abs]
        using pow_le_pow_left₀ (norm_nonneg _) (norm_deriv_le_of_lipschitz (x₀ := z) (hK u)) 2
  obtain ⟨B,hB⟩ := hB
  let f := S.indicator (fun _ => B)
  have hf : Integrable f := integrable_indicator_iff measurableSet_Icc |>.mpr (integrableOn_const measure_Icc_lt_top.ne)
  have hi := hf.mul_prod (integrableOn_const (C := (1:ℝ)) (s := J) (μ := volume) measure_Icc_lt_top.ne)
  apply hi.mono' (measurable_relativeSpaceEnergy e b).aestronglyMeasurable
  have hmem : ∀ᵐ p : ℝ × ℝ ∂volume.prod (volume.restrict J), p.2 ∈ J :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc)
  filter_upwards [hmem] with p hp
  rcases p with ⟨u,z⟩
  change ‖relativeSpaceEnergy e b u z‖ ≤ f u * 1
  by_cases hu : u ∈ S
  · simpa [f,hu] using hB u hu z hp
  · have harg : 1 ≤ |u| := by
      by_contra! hh
      exact hu ⟨(abs_lt.mp hh).1.le,(abs_lt.mp hh).2.le⟩
    have hz : z ∈ Set.Ioo 0 1 := ⟨hc.trans_le hp.1,hp.2.trans_lt hd⟩
    simp [relativeSpaceEnergy_off e b hz harg,f,hu]


/-- Equations (5) and (6) on one angular interval. The derivative is evaluated
at a fixed spatial argument. The only hypotheses concern the interval itself. -/
theorem relative_spatial_bin_bound (m b : ℕ) {c d ε : ℝ} (hcd : c < d)
    (hc : 1/3 ≤ c) (hd : d ≤ 1/2) (hε : 0 < ε)
    (hx : ∀ z ∈ Set.Icc c d, |3-6*z| ≤ 1-ε) (hwidth : d-c ≤ kernelScale m/32) :
    (∫ z in Set.Icc c d, ((triangleKernel (m+b+1) z - triangleKernel (m+b) z)/triangleKernel m z)^2) ≤
      ((4*(384+1/ε))^2/16)*(kernelScale m/4)*
        ((2/(d-c))*(∫ z in Set.Icc c d, ∫ u, relativeSpaceEnergy false b u z) +
          (2*(d-c))*(∫ z in Set.Icc c d, ∫ u, relativeSpaceEnergy true b u z)) := by
  let I := Set.Icc c d
  let L := d-c
  let E (e : Bool) (u : ℝ) := ∫ z in I, relativeSpaceEnergy e b u z
  let M (u : ℝ) := (2/L)*E false u+(2*L)*E true u
  have hL : 0 < L := sub_pos.mpr hcd
  have hI (z : ℝ) (hz : z ∈ I) : z ∈ Set.Icc (1/3:ℝ) (1/2) := ⟨hc.trans hz.1,hz.2.trans hd⟩
  have hD (z : ℝ) (hz : z ∈ I) : 0 < triangleKernel m z := by
    rw [triangleKernel_eq_relativeProfile]
    exact div_pos (relativeProfile_pos m (hI z hz) hε (hx z hz)) (by norm_num)
  have hcount (z : ℝ) (hz : z ∈ I) := relativeActive_card_le (m := m) (I := I)
    (hI z hz) hε (hx z hz) (fun w hw => (abs_le.mpr
      (show -(d-c) ≤ w-z ∧ w-z ≤ d-c by constructor <;> linarith [hw.1,hw.2,hz.1,hz.2])).trans hwidth)
  have hi (e : Bool) := integrable_relativeSpaceEnergy e b
    (show 0 < c by linarith) (show d < 1 by linarith)
  have hEi (e : Bool) : Integrable (E e) := (hi e).integral_prod_left
  have he (e : Bool) (u : ℝ) : 0 ≤ E e u := integral_nonneg (relativeSpaceEnergy_nonneg e b u)
  have hM : Integrable M := ((hEi false).const_mul (2/L)).add ((hEi true).const_mul (2*L))
  have hM₀ (u) : 0 ≤ M u := add_nonneg (mul_nonneg (by positivity) (he _ _)) (mul_nonneg (by positivity) (he _ _))
  obtain ⟨K,hK⟩ := relativeTail_param_lip b
  have hbound (z) (hz : z ∈ I) (u) : relativeTail b z u^2 ≤ M u := by
    have h := relative_bin_sobolev (hK u) hcd hz
    change L*relativeTail b z u^2 ≤ 2*E false u+2*L^2*E true u at h
    dsimp only [M]
    calc
      _ ≤ (2*E false u+2*L^2*E true u)/L := (le_div_iff₀ hL).mpr (by linarith only [h])
      _ = _ := by field_simp
  have h := relative_bin_jensen m b (I := I) (Set.Icc_subset_Icc (by linarith : 0 ≤ c) (by linarith : d ≤ 1))
    measurableSet_Icc (show 0 ≤ 4*(384+1/ε) by positivity) hD hcount hM hM₀ hbound
  have hE (e : Bool) : (∫ u, E e u) = ∫ z in I, ∫ u, relativeSpaceEnergy e b u z :=
    integral_integral_swap (hi e)
  dsimp only [M] at h
  rw [integral_add ((hEi false).const_mul _) ((hEi true).const_mul _),
    integral_const_mul,integral_const_mul,hE false,hE true] at h
  exact h

end Favard
