import Favard.ExteriorVanishCutoffs
import Favard.ExteriorUI
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! The exterior limit from disjoint blocks, uniform absolute continuity,
and the integrated cubic estimate on sets exhausting the angular interval. -/
noncomputable section
open MeasureTheory Set Filter Topology
namespace Favard

private theorem slope_block_estimate {n m L s : ℕ} (hm : 0 < m) (hn : s+L*m ≤ n)
    {t d K : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (hd : 0 < d) (hK : 0 < K)
    (hE : d*m ≤ energy m t) (h3 : spatialCubic m t ≤ K*(m:ℝ)^2) :
    slopeLength n t ≤ 32/(d*m) + (1-d^2/(256*K))^L * slopeLength s t := by
  have hh := (hit_antitone ht hn).trans (hit_disjoint_blocks_of_energy_cubic hm L s ht hd hK hE h3)
  have hu := mul_le_mul_of_nonneg_left hh (show 0 ≤ 1+t by linarith)
  have he (k : ℕ) : (1+t)*hit t k = slopeLength k t := by unfold hit; field_simp
  rw [he,mul_add,mul_left_comm (1+t) _ (hit t s),he] at hu
  refine hu.trans (add_le_add ?_ le_rfl)
  calc
    _ ≤ 2*(16/(d*m)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by ring

private theorem integral_good_blocks {a b : ℝ} (ha : 1/2 < a) (hab : a ≤ b) (hb : b ≤ 1)
    {n m L s : ℕ} (hm : 0 < m) (hn : s+L*m ≤ n) {d K : ℝ} (hd : 0 < d) (hK : 0 < K)
    (hp : d^2/(256*K) ≤ 1) {E : Set ℝ} (hE : MeasurableSet E)
    (hg : ∀ t ∈ Ioc a b \ E, d*m ≤ energy m t ∧ spatialCubic m t ≤ K*(m:ℝ)^2) :
    (∫ t in Ioc a b \ E, slopeLength n t) ≤
      (b-a)*(32/(d*m)) + (1-d^2/(256*K))^L*(∫ t in a..b, slopeLength s t) := by
  let J := Ioc a b
  let G := J \ E
  have hi (k : ℕ) : IntegrableOn (slopeLength k) J :=
    ((continuous_slopeLength k).intervalIntegrable _ _).1
  have hsub : G ⊆ J := sdiff_subset
  have hfin : volume G ≠ ⊤ := measure_ne_top_of_subset hsub measure_Ioc_lt_top.ne
  have hq := pow_nonneg (sub_nonneg.mpr hp) L
  calc
    _ ≤ ∫ t in G, (32/(d*m) + (1-d^2/(256*K))^L*slopeLength s t) := by
      apply setIntegral_mono_on ((hi n).mono_set hsub)
        ((integrableOn_const hfin).add (((hi s).mono_set hsub).const_mul _)) (measurableSet_Ioc.diff hE)
      intro t ht
      exact slope_block_estimate hm hn (by linarith [ht.1.1]) (ht.1.2.trans hb) hd hK
        (hg t ht).1 (hg t ht).2
    _ = volume.real G*(32/(d*m)) + (1-d^2/(256*K))^L*(∫ t in G, slopeLength s t) := by
      rw [integral_add (integrableOn_const hfin) (((hi s).mono_set hsub).const_mul _),
        setIntegral_const,integral_const_mul,smul_eq_mul]
    _ ≤ _ := by
      rw [intervalIntegral.integral_of_le hab]
      apply add_le_add
      · refine mul_le_mul_of_nonneg_right ((measureReal_mono hsub measure_Ioc_lt_top.ne).trans_eq ?_) (by positivity)
        exact Real.volume_real_Ioc_of_le hab
      · exact mul_le_mul_of_nonneg_left (setIntegral_mono_set (hi s)
          (Eventually.of_forall fun t => (slopeLength_pos s t).le) hsub.eventuallySubset) hq

/-- For each angular tolerance, the normalized integral over the successful
angles vanishes up to that tolerance, outside a set of prescribed measure. -/
theorem exterior_good_integrals {a b : ℝ} (ha : 1/2 < a) (hab : a ≤ b) (hb : b ≤ 1)
    (hr : ∀ᵐ t ∂volume.restrict (Ioc a b), 0 < limitingRate t)
    (hc : exteriorCubicExhaustion a b) (ho : exteriorIntervalOrder a b)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∃ E : Set ℝ, MeasurableSet E ∧ E ⊆ Ioc a b ∧ volume.real E < δ ∧
      (n:ℝ)/Real.log n*(∫ t in Ioc a b \ E, slopeLength n t) < ε := by
  obtain ⟨B,hB,hord⟩ := ho
  obtain ⟨d,K,hd,hK,hp,hmom⟩ := exterior_moment_cutoffs ha hb hr hc hδ
  let q := 1-d^2/(256*K)
  have hq : 0 ≤ q := sub_nonneg.mpr hp
  have hq' : q < 1 := by dsimp [q]; linarith only [show 0 < d^2/(256*K) by positivity]
  have hqt : Tendsto (fun j : ℕ => q^j*(4*B)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq hq').mul_const (4*B)
  obtain ⟨L,hL,hLc⟩ := ((eventually_ge_atTop (1:ℕ)).and
    (hqt.eventually_lt_const (show 0 < ε/3 by positivity))).exists
  have hL' : 0 < L := by omega
  have hdiv : 0 < 2*L := by omega
  obtain ⟨M,hM⟩ := eventually_atTop.mp hmom
  let C := (128*(L:ℝ)*(b-a))/d
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (3*C/ε))
  filter_upwards [hlog,eventually_ge_atTop ((M+2)*(2*L))] with n hlogn hn
  let m := n/(2*L)
  let s := L*m
  have hmM : M+2 ≤ m := (Nat.le_div_iff_mul_le hdiv).mpr hn
  have hm : 0 < m := by omega
  have hms : m ≤ s := Nat.le_mul_of_pos_left m hL'
  have hs : 2 ≤ s := by omega
  have hsn : s+L*m ≤ n := by
    change L*m+L*m ≤ n
    calc
      _ = m*(2*L) := by ring
      _ ≤ _ := Nat.div_mul_le_self n (2*L)
  have hn₀ : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hns : n ≤ 4*s := by
    have hh' : n < (2*L)*(m+1) := Nat.lt_mul_div_succ n hdiv
    refine hh'.le.trans ?_
    calc
      _ ≤ (2*L)*(m+m) := Nat.mul_le_mul_left _ (by omega)
      _ = 4*s := by dsimp [s]; ring
  have hns' : (n:ℝ) ≤ 4*s := by exact_mod_cast hns
  have hnlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hspos : 0 < (s:ℝ) := by exact_mod_cast (show 0 < s by omega)
  have hmpos : 0 < (m:ℝ) := by exact_mod_cast hm
  let r := (n:ℝ)/Real.log n
  have hrpos : 0 < r := div_pos hn₀ hnlog
  obtain ⟨E,hE,hEJ,hEδ,hgood⟩ := hM m (by omega)
  let J := Ioc a b
  have hinon (k : ℕ) : 0 ≤ ∫ t in a..b, slopeLength k t := intervalIntegral.integral_nonneg_of_forall hab
    (fun t => (slopeLength_pos k t).le)
  have hfirst : r*((b-a)*(32/(d*m))) ≤ ε/3 := by
    have hn' : (n:ℝ) ≤ 4*((L:ℝ)*m) := by exact_mod_cast hns
    have hc' : (n:ℝ)*((b-a)*(32/(d*m))) ≤ C := by
      calc
        _ ≤ (4*((L:ℝ)*m))*((b-a)*(32/(d*m))) :=
          mul_le_mul_of_nonneg_right hn' (by positivity [sub_nonneg.mpr hab])
        _ = _ := by dsimp [C]; field_simp; ring
    change 3*C/ε ≤ Real.log n at hlogn
    have hh := (div_le_iff₀ hε).mp hlogn
    change ((n:ℝ)/Real.log n)*_ ≤ _
    rw [div_mul_eq_mul_div,div_le_iff₀ hnlog]
    linarith only [hh,hc']
  have hsuf : r*(∫ t in a..b, slopeLength s t) ≤ 4*B := by
    have hlogsn := Real.log_le_log hspos (show (s:ℝ) ≤ n by exact_mod_cast (show s ≤ n by omega))
    have hh := mul_le_mul_of_nonneg_right hns' (hinon s)
    rw [mul_assoc] at hh
    change ((n:ℝ)/Real.log n)*_ ≤ _
    rw [div_mul_eq_mul_div,div_le_iff₀ hnlog]
    linarith only [hh,hord s hs,mul_le_mul_of_nonneg_left hlogsn hB.le]
  have hblock := integral_good_blocks ha hab hb hm hsn hd hK hp hE hgood
  have hgood' : r*(∫ t in J \ E, slopeLength n t) ≤ ε/3+q^L*(4*B) := by
    refine (mul_le_mul_of_nonneg_left hblock hrpos.le).trans ?_
    rw [mul_add,mul_left_comm r ((1-d^2/(256*K))^L)]
    exact add_le_add hfirst (mul_le_mul_of_nonneg_left hsuf (pow_nonneg hq _))
  refine ⟨E,hE,hEJ,hEδ,?_⟩
  change r*(∫ t in J \ E, slopeLength n t) < ε
  linarith only [hgood',hLc,hε]

/-- Uniform absolute continuity pays for the exceptional directions in the
integrated exterior estimate. -/
theorem exterior_interval_vanish {a b : ℝ} (ha : 1/2 < a) (hab : a ≤ b) (hb : b ≤ 1)
    (hr : ∀ᵐ t ∂volume.restrict (Ioc a b), 0 < limitingRate t)
    (hc : exteriorCubicExhaustion a b) (hui : exteriorUniformIntegral a b)
    (ho : exteriorIntervalOrder a b) :
    Tendsto (fun n : ℕ => (n:ℝ)*(∫ t in a..b, slopeLength n t)/Real.log n) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,hδ,hsmall⟩ := hui (ε/2) (by positivity)
  filter_upwards [hsmall, exterior_good_integrals ha hab hb hr hc ho (show 0 < ε/2 by positivity) hδ,
    eventually_ge_atTop (2:ℕ)] with n hsmall hg hn
  obtain ⟨E,hE,hEJ,hEδ,hgood⟩ := hg
  have hsplit : (∫ t in a..b, slopeLength n t) = (∫ t in Ioc a b \ E, slopeLength n t) +
      (∫ t in E, slopeLength n t) := by
    rw [intervalIntegral.integral_of_le hab,setIntegral_sdiff hE ((continuous_slopeLength n).intervalIntegrable _ _).1 hEJ]; ring
  have hnlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hnon := intervalIntegral.integral_nonneg_of_forall hab (fun t => (slopeLength_pos n t).le) (μ:=volume)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg _) hnon) hnlog.le),
    ← div_mul_eq_mul_div,hsplit,mul_add]
  linarith only [hgood,hsmall E hE hEJ hEδ]

/-- A fixed-exterior rate bound supplies the positive limiting rate and the
integrated order bound used for the untreated suffix. -/
theorem exteriorVanishing_of_cubic_and_uniform
    (hc : ∀ a : ℝ, 1/2 < a → a < 1 → exteriorCubicExhaustion a 1)
    (hui : ∀ a : ℝ, 1/2 < a → a < 1 → exteriorUniformIntegral a 1)
    (hr : ∀ a : ℝ, 1/2 < a → a < 1 → exteriorRateBound a 1) : exteriorVanishing := by
  intro a ha hb
  obtain ⟨C,hC,W,_hWi,h⟩ := hr a ha hb
  exact exterior_interval_vanish ha hb.le le_rfl ((limiting_exterior_bound ha le_rfl hC h).mono
    fun _ ht => ht.1) (hc a ha hb) (hui a ha hb) (exteriorIntervalOrder_of_rate ha hb.le le_rfl (hr a ha hb))

/-- The small-exceptional-set estimate implies convergence in measure
before uniform absolute continuity is used. -/
theorem exterior_tendstoInMeasure {a b : ℝ} (ha : 1/2 < a) (hab : a ≤ b) (hb : b ≤ 1)
    (hr : ∀ᵐ t ∂volume.restrict (Ioc a b), 0 < limitingRate t)
    (hc : exteriorCubicExhaustion a b) (ho : exteriorIntervalOrder a b) :
    TendstoInMeasure (volume.restrict (Ioc a b))
      (fun (n : ℕ) t => (n:ℝ)/Real.log n * slopeLength n t) atTop (fun _ => (0:ℝ)) := by
  let J := Ioc a b
  let : IsFiniteMeasure (volume.restrict (Ioc a b)) := isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  rw [tendstoInMeasure_iff_measureReal_dist]
  intro θ hθ
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [exterior_good_integrals ha hab hb hr hc ho (show 0 < θ*ε/2 by positivity)
    (show 0 < ε/2 by positivity),eventually_ge_atTop (2:ℕ)] with n hg hn
  obtain ⟨E,hE,hEJ,hEδ,hgood⟩ := hg
  let r := (n:ℝ)/Real.log n
  have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hn' : 0 ≤ r := div_nonneg (Nat.cast_nonneg n) hlog.le
  let H := {t | θ ≤ r*slopeLength n t}
  have hH : MeasurableSet H := measurableSet_le measurable_const
    (measurable_const.mul (continuous_slopeLength n).measurable)
  have hnon (t : ℝ) : 0 ≤ r*slopeLength n t := mul_nonneg hn' (slopeLength_pos n t).le
  have heq : {x : ℝ | θ ≤ dist (r*slopeLength n x) 0} = H := by
    ext x; simp only [mem_ofPred_eq,H,Real.dist_eq,sub_zero,abs_of_nonneg (hnon x)]
  change dist ((volume.restrict J).real {x : ℝ | θ ≤ dist (r*slopeLength n x) 0}) 0 < ε
  rw [heq,Real.dist_eq,sub_zero,abs_of_nonneg measureReal_nonneg,measureReal_restrict_apply hH]
  have hi : IntegrableOn (fun t => r*slopeLength n t) (J \ E) :=
    ((((continuous_slopeLength n).intervalIntegrable a b).1).mono_set sdiff_subset).const_mul _
  have hm := mul_meas_ge_le_integral_of_nonneg (μ:=volume.restrict (J \ E))
    (Eventually.of_forall hnon) hi θ
  change θ*(volume.restrict (J \ E)).real H ≤ _ at hm
  rw [measureReal_restrict_apply hH,integral_const_mul] at hm
  have hmeas : volume.real (H ∩ (J \ E)) < ε/2 := by
    apply (mul_lt_mul_iff_right₀ hθ).mp
    change r*(∫ t in J \ E, slopeLength n t) < θ*ε/2 at hgood
    linarith only [hm,hgood]
  have hsub : H ∩ J ⊆ E ∪ (H ∩ (J \ E)) := by
    intro x hx
    by_cases h : x ∈ E
    · exact Or.inl h
    · exact Or.inr ⟨hx.1,hx.2,h⟩
  have hf : volume (E ∪ (H ∩ (J \ E))) ≠ ⊤ :=
    measure_ne_top_of_subset (union_subset hEJ (inter_subset_right.trans sdiff_subset)) measure_Ioc_lt_top.ne
  linarith only [(measureReal_mono hsub hf).trans (measureReal_union_le _ _),hEδ,hmeas]

/-- The two remaining exterior inputs are the compact-interval angular rate
majorant and the integrated cubic bound on exhausting sets. -/
theorem exteriorVanishing_of_rate_cubic
    (hr : ∀ a : ℝ, 1/2 < a → a < 1 → exteriorRateBound a 1)
    (hc : ∀ a : ℝ, 1/2 < a → a < 1 → exteriorCubicExhaustion a 1) : exteriorVanishing :=
  exteriorVanishing_of_cubic_and_uniform hc (fun a ha hb =>
    exteriorUniformIntegral_of_rate ha le_rfl (hr a ha hb)) hr

end Favard
