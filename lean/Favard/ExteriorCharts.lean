import Favard.TriplePatternsBudget
import Favard.ExteriorVanish
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! Summation of the residual charts and change from normalized angles z
to slopes t=z/(1-z) on the exterior band. -/
noncomputable section
open MeasureTheory Set Filter
namespace Favard
open TriplePatterns

/-- Each residual chart has its original finite-prefix normalization.
Only pairs of split levels with s < m < n occur in the cubic. -/
theorem angular_cubic_of_chart_bound {G : Set ℝ} (hG : MeasurableSet G)
    (hband : G ⊆ Icc (1/3:ℝ) (1/2)) {B : ℝ} (hB : 0 ≤ B)
    (hchart : ∀ j s : ℕ, normalizedChart G j s ≤ B) :
    ∃ A : ℝ, 0 < A ∧ ∀ n : ℕ, (∫ z in G, spatialCubic n (bandSlope z)) ≤ A*(1+(n:ℝ))^2 := by
  obtain ⟨C,hC,hres⟩ := cubic_angular_remainder
  refine ⟨C+12*B,by positivity,?_⟩
  intro n
  have inner (m : ℕ) : (∑ s ∈ Finset.range m, normalizedChart G (m-1-s) s) ≤ (m:ℝ)*B := by
    exact (Finset.sum_le_sum (fun s (_ : s ∈ Finset.range m) => hchart (m-1-s) s)).trans_eq (by simp)
  have hsum : (∑ m ∈ Finset.range n, ∑ s ∈ Finset.range m, normalizedChart G (m-1-s) s) ≤ (n:ℝ)^2*B := by
    calc
      _ ≤ ∑ _m ∈ Finset.range n, (n:ℝ)*B := Finset.sum_le_sum fun m hm => (inner m).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.mem_range.mp hm).le) hB)
      _ = _ := by simp; ring
  have hr := (hres n G hG hband).2.2
  change (∫ z in G, spatialCubic n (bandSlope z)) - _ ≤ C*((n:ℝ)+1) at hr
  have hn : 0 ≤ (n:ℝ) := n.cast_nonneg
  have h₁ : (n:ℝ)+1 ≤ (1+(n:ℝ))^2 := by nlinarith [sq_nonneg (n:ℝ)]
  have h₂ : (n:ℝ)^2 ≤ (1+(n:ℝ))^2 := by nlinarith
  linarith only [hr,hsum,mul_le_mul_of_nonneg_left h₁ hC.le,mul_le_mul_of_nonneg_right h₂ hB]

private theorem slope_deriv {z : ℝ} (hz : z ∈ Icc (1/3:ℝ) (1/2)) :
    HasDerivAt bandSlope (1/(1-z)^2) z := by
  have hp : 0 < 1-z := by linarith [hz.2]
  have h := (hasDerivAt_id z).div ((hasDerivAt_id z).const_sub 1) hp.ne'
  convert! h using 1
  dsimp
  ring

private theorem slope_inj : InjOn bandSlope (Icc (1/3:ℝ) (1/2)) := by
  intro x hx y hy h
  change x/(1-x)=y/(1-y) at h
  have hx' : 0 < 1-x := by linarith [hx.2]
  have hy' : 0 < 1-y := by linarith [hy.2]
  have he := (div_eq_div_iff hx'.ne' hy'.ne').mp h
  linarith only [he]

private theorem bandSlope_jacobian_le {z : ℝ} (hz : z ∈ Icc (1/3:ℝ) (1/2)) :
    |1/(1-z)^2| ≤ 4 := by
  have hz' : 1/2 ≤ 1-z := by linarith [hz.2]
  have hp : 0 < 1-z := by linarith
  rw [abs_of_nonneg (by positivity),div_le_iff₀ (sq_pos_of_pos hp)]
  nlinarith only [pow_le_pow_left₀ (show (0:ℝ) ≤ 1/2 by norm_num) hz' 2]

/-- The Jacobian of the z-to-t map is at most four, for both the cubic
integral and the size of its exceptional set. -/
theorem integral_bandSlope_image_le {S : Set ℝ} (hS : MeasurableSet S)
    (hband : S ⊆ Icc (1/3:ℝ) (1/2)) {f : ℝ → ℝ} (hf : ∀ x, 0 ≤ f x)
    (hi : IntegrableOn (fun z => f (bandSlope z)) S) :
    (∫ t in bandSlope '' S, f t) ≤ 4 * ∫ z in S, f (bandSlope z) := by
  have hj := integral_image_eq_integral_abs_deriv_smul hS (fun z hz => (slope_deriv (hband hz)).hasDerivWithinAt)
    (slope_inj.mono hband) f
  rw [hj,← integral_const_mul]
  simp only [smul_eq_mul]
  refine integral_mono_of_nonneg (Eventually.of_forall (fun z => mul_nonneg (abs_nonneg _) (hf _))) (hi.const_mul _) ?_
  filter_upwards [ae_restrict_mem hS] with z hz
  exact mul_le_mul_of_nonneg_right (bandSlope_jacobian_le (hband hz)) (hf _)

private theorem image_measure_bound {S : Set ℝ} (hS : MeasurableSet S)
    (hband : S ⊆ Icc (1/3:ℝ) (1/2)) :
    volume.real (bandSlope '' S) ≤ 4*volume.real S := by
  simpa only [setIntegral_const,smul_eq_mul,mul_one] using integral_bandSlope_image_le hS hband
    (f:=fun _ => (1:ℝ)) (fun _ => zero_le_one) (integrableOn_const (measure_ne_top_of_subset hband measure_Icc_lt_top.ne))

private theorem spatialCubic_bounded (n : ℕ) (t : ℝ) : spatialCubic n t ≤ ((4:ℝ)^n)^2 := by
  calc
    _ ≤ ∫ x, ((4:ℝ)^n)^2*Z n t x := by
      refine integral_mono (integrable_Z_cube n t) ((integrable_Z n t).const_mul _) ?_
      intro x; change Z n t x^(2+1) ≤ _; rw [pow_succ]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Z_nonneg ..) (Z_le_pow ..) 2) (Z_nonneg ..)
    _ = _ := by rw [integral_const_mul,integral_Z,mul_one]

private theorem integrable_cubic_comp (n : ℕ) {f : ℝ → ℝ} (hf : Measurable f)
    {S : Set ℝ} (hS : volume S ≠ ⊤) : IntegrableOn (fun z => spatialCubic n (f z)) S := by
  refine IntegrableOn.of_bound hS.lt_top ((measurable_spatialCubic n).comp hf).aestronglyMeasurable
    (((4:ℝ)^n)^2) (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ spatialCubic n (f z) from integral_nonneg fun x => pow_nonneg (Z_nonneg n (f z) x) 3)]
  exact spatialCubic_bounded _ _

/-- A common bound on every normalized chart for each good angular set.
The good sets and constants may depend on the desired measure tolerance. -/
def compactChartExhaustion : Prop :=
  ∀ η : ℝ, 0 < η → ∃ G : Set ℝ, IsCompact G ∧ G ⊆ Icc (1/3:ℝ) (1/2) ∧
    volume.real (Icc (1/3:ℝ) (1/2) \ G) < η ∧
      ∃ B : ℝ, 0 ≤ B ∧ ∀ j s : ℕ, normalizedChart G j s ≤ B

/-- Exhausting the normalized angular band by chart-good compact sets implies
the integrated cubic hypothesis on every fixed exterior slope interval. -/
theorem exteriorCubicExhaustion_of_charts (h : compactChartExhaustion)
    {a b : ℝ} (ha : 1/2 ≤ a) (hb : b ≤ 1) : exteriorCubicExhaustion a b := by
  intro η hη
  let V := Icc (1/3:ℝ) (1/2)
  obtain ⟨G,hGc,hGV,hmiss,B,hB,hchart⟩ := h (η/4) (by positivity)
  obtain ⟨A,hA,hcub⟩ := angular_cubic_of_chart_bound hGc.measurableSet hGV hB hchart
  let U := bandSlope '' G
  have hU : IsCompact U := hGc.image_of_continuousOn
    (fun z hz => (slope_deriv (hGV hz)).continuousAt.continuousWithinAt)
  let J := Ioc a b
  let F := J ∩ U
  have hex : J \ F ⊆ bandSlope '' (V \ G) := by
    rintro t ⟨ht,htF⟩
    have ht' : 0 < 1+t := by linarith [ht.1]
    let z := t/(1+t)
    have hz : z ∈ V := ⟨(le_div_iff₀ ht').mpr (by linarith [ht.1]),
      (div_le_iff₀ ht').mpr (by linarith [ht.2])⟩
    have he : bandSlope z = t := by dsimp [bandSlope,z]; field_simp; ring
    exact ⟨z,⟨hz,fun hg => htF ⟨ht,⟨z,hg,he⟩⟩⟩,he⟩
  have hvs : bandSlope '' (V \ G) ⊆ Icc (1/2:ℝ) 1 := by
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨(slope_facts hz.1).1,(slope_facts hz.1).2.1⟩
  have hf : volume.real (J \ F) < η := by
    have hh := (measureReal_mono hex (measure_ne_top_of_subset hvs measure_Icc_lt_top.ne)).trans
      (image_measure_bound (measurableSet_Icc.diff hGc.measurableSet) sdiff_subset)
    linarith only [hh,hmiss]
  refine ⟨F,measurableSet_Ioc.inter hU.measurableSet,inter_subset_left,hf,4*A,by positivity,?_⟩
  intro n
  have hn (t : ℝ) : 0 ≤ spatialCubic n t := integral_nonneg fun x => pow_nonneg (Z_nonneg ..) _
  have hfin : volume U ≠ ⊤ := hU.measure_lt_top.ne
  have hi : IntegrableOn (spatialCubic n) U := integrable_cubic_comp n measurable_id hfin
  calc
    _ ≤ ∫ t in U, spatialCubic n t := setIntegral_mono_set hi (Eventually.of_forall hn) inter_subset_right.eventuallySubset
    _ ≤ 4*∫ z in G, spatialCubic n (bandSlope z) :=
      integral_bandSlope_image_le hGc.measurableSet hGV hn
        (integrable_cubic_comp n (by unfold bandSlope; fun_prop) hGc.measure_lt_top.ne)
    _ ≤ 4*(A*(1+(n:ℝ))^2) := mul_le_mul_of_nonneg_left (hcub n) (by norm_num)
    _ = _ := by ring

end Favard
