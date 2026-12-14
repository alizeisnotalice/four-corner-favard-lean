import Favard.AngularDensity
import Favard.ExteriorBlocksMoments

/-! Energy and cubic moment cutoffs on a fixed slope interval. -/
noncomputable section
open MeasureTheory Set Filter Topology
namespace Favard

def spatialCubic (m : ℕ) (t : ℝ) := ∫ x, Z m t x ^ 3

private theorem measurable_Z_pair (m : ℕ) : Measurable (fun p : ℝ × ℝ => Z m p.1 p.2) := by
  induction m with
  | zero => exact (measurable_const.indicator measurableSet_Icc).comp measurable_snd
  | succ m ih =>
    have h (f : ℝ × ℝ → ℝ) (hf : Measurable f) :
        Measurable (fun p : ℝ × ℝ => Z m p.1 (f p)) := ih.comp (measurable_fst.prodMk hf)
    simp only [Z_succ]
    exact (((h _ (by fun_prop)).add (h _ (by unfold normShift; fun_prop))).add
      (h _ (by unfold normShift; fun_prop))).add (h _ (by fun_prop))

private theorem measurable_energy_all (m : ℕ) : Measurable (energy m) :=
  ((measurable_Z_pair m).pow_const 2).stronglyMeasurable.integral_prod_right'.measurable

theorem measurable_spatialCubic (m : ℕ) : Measurable (spatialCubic m) :=
  ((measurable_Z_pair m).pow_const 3).stronglyMeasurable.integral_prod_right'.measurable

private theorem spatialCubic_nonneg (m : ℕ) (t : ℝ) : 0 ≤ spatialCubic m t :=
  integral_nonneg fun x => pow_nonneg (Z_nonneg m t x) _

private theorem spatialCubic_le (m : ℕ) (t : ℝ) : spatialCubic m t ≤ ((4:ℝ)^m)^2 := by
  have hI : Integrable (fun x => Z m t x ^ 3) := by
    simp_rw [pow_succ _ 2]
    exact (integrable_Z_sq m t).mul_bdd (integrable_Z m t).aestronglyMeasurable
      (c := 4^m) (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs,abs_of_nonneg (Z_nonneg m t x)]; exact Z_le_pow ..)
  calc
    _ ≤ ∫ x, ((4:ℝ)^m)^2 * Z m t x := by
      apply integral_mono hI ((integrable_Z _ _).const_mul _)
      intro x; change Z m t x ^ (2+1) ≤ _; rw [pow_succ]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Z_nonneg ..) (Z_le_pow ..) 2) (Z_nonneg ..)
    _ = _ := by rw [integral_const_mul, integral_Z, mul_one]

/-- Integrated cubic estimates on measurable sets exhausting the slope interval,
with constants allowed to depend on the chosen set. -/
def exteriorCubicExhaustion (a b : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ G : Set ℝ, MeasurableSet G ∧ G ⊆ Ioc a b ∧
    volume.real (Ioc a b \ G) < η ∧ ∃ A : ℝ, 0 < A ∧ ∀ m : ℕ,
      (∫ t in G, spatialCubic m t) ≤ A*(1+(m:ℝ))^2

private theorem energy_eventual_linear {a b : ℝ} (ha : 1/2 < a) (hb : b ≤ 1)
    (hr : ∀ᵐ t ∂volume.restrict (Ioc a b), 0 < limitingRate t) :
    ∀ᵐ t ∂volume.restrict (Ioc a b), ∃ d : ℝ, 0 < d ∧ ∀ᶠ m : ℕ in atTop, d*m ≤ energy m t := by
  have hsub : Ioc a b ⊆ Ioc (1/2:ℝ) 1 := Ioc_subset_Ioc ha.le hb
  have he := (angular_density_expansion (σ:=0) le_rfl (by linarith [densityExponent_gt])).2.2.2
  filter_upwards [hr, he.filter_mono (ae_mono (Measure.restrict_mono_set volume hsub))] with t ht hh
  simp only [Real.rpow_zero,one_pow,one_mul] at hh
  refine ⟨limitingRate t,ht,?_⟩
  obtain ⟨M,hM⟩ := exists_nat_ge ((limitingRateEnvelope 1 t - limitingRateOffset t)/limitingRate t)
  filter_upwards [eventually_ge_atTop M] with m hm
  have hbound := (div_le_iff₀ ht).mp (hM.trans (show (M:ℝ) ≤ m by exact_mod_cast hm))
  linarith only [hbound,(abs_le.mp (hh m)).1]

private theorem energy_cutoff {a b : ℝ} (ha : 1/2 < a) (hb : b ≤ 1)
    (hr : ∀ᵐ t ∂volume.restrict (Ioc a b), 0 < limitingRate t) {η : ℝ} (hη : 0 < η) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ m : ℕ in atTop,
      volume.real (Ioc a b ∩ {t | energy m t < d*m}) < η := by
  let J := Ioc a b
  let E := fun j : ℕ => J ∩ ⋃ m : ℕ, ⋃ (_ : j ≤ m), {t | energy m t < (m:ℝ)/((j:ℝ)+1)}
  have hE (j : ℕ) : MeasurableSet (E j) := measurableSet_Ioc.inter
    (MeasurableSet.iUnion fun m => MeasurableSet.iUnion fun _ => measurableSet_lt (measurable_energy_all m) measurable_const)
  have hmono : Antitone E := by
    intro i j hij t ht
    obtain ⟨m,hm,htm⟩ := mem_iUnion₂.mp ht.2
    exact ⟨ht.1,mem_iUnion₂.mpr ⟨m,hij.trans hm, htm.trans_le
      (div_le_div_of_nonneg_left (Nat.cast_nonneg (α:=ℝ) m) (show 0 < (i:ℝ)+1 by positivity) (show (i:ℝ)+1 ≤ (j:ℝ)+1 by exact_mod_cast Nat.succ_le_succ hij))⟩⟩
  have hnull : volume (⋂ j, E j) = 0 := by
    apply (measure_eq_zero_iff_ae_notMem).mpr
    have he := (ae_restrict_iff' measurableSet_Ioc).mp (energy_eventual_linear ha hb hr)
    filter_upwards [he] with t ht H
    have hj := mem_iInter.mp H
    obtain ⟨d,hd,h⟩ := ht (hj 0).1
    obtain ⟨M,hM⟩ := eventually_atTop.mp h
    obtain ⟨k,hk⟩ := exists_nat_ge (1/d)
    let j := max M k
    obtain ⟨m,hm,htm⟩ := mem_iUnion₂.mp (hj j).2
    have hj' : 1/d ≤ (j:ℝ)+1 :=
      hk.trans ((show (k:ℝ) ≤ j by exact_mod_cast le_max_right M k).trans (by linarith))
    have hfrac : (m:ℝ)/((j:ℝ)+1) ≤ d*m := by
      rw [div_le_iff₀ (by positivity)]
      have hh := (div_le_iff₀ hd).mp hj'
      calc
        _ = (m:ℝ)*1 := by ring
        _ ≤ (m:ℝ)*(((j:ℝ)+1)*d) := mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)
        _ = _ := by ring
    exact (not_lt_of_ge (hM m ((le_max_left _ _).trans hm))) (htm.trans_le hfrac)
  have hfinite (j : ℕ) : volume (E j) ≠ ⊤ := measure_ne_top_of_subset inter_subset_left measure_Ioc_lt_top.ne
  have hlim := tendsto_measure_iInter_atTop (fun j => (hE j).nullMeasurableSet) hmono ⟨0,hfinite 0⟩
  rw [hnull] at hlim
  have hreal : Tendsto (fun j => volume.real (E j)) atTop (𝓝 0) := by
    simpa only [ENNReal.toReal_zero,Measure.real,Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim
  obtain ⟨j,hj⟩ := (hreal.eventually_lt_const hη).exists
  refine ⟨1/((j:ℝ)+1),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop j] with m hm
  apply lt_of_le_of_lt (measureReal_mono (s₂:=E j) ?_ (hfinite j)) hj
  intro t ht
  exact ⟨ht.1,mem_iUnion₂.mpr ⟨m,hm,by simpa only [div_mul_eq_mul_div,one_mul] using ht.2⟩⟩

/-- Outside a measurable set of arbitrarily small length both actual moment
cutoffs hold, with d and K fixed before the depth grows. -/
theorem exterior_moment_cutoffs {a b : ℝ} (ha : 1/2 < a) (hb : b ≤ 1)
    (hr : ∀ᵐ t ∂volume.restrict (Ioc a b), 0 < limitingRate t)
    (hc : exteriorCubicExhaustion a b) {η : ℝ} (hη : 0 < η) :
    ∃ d K : ℝ, 0 < d ∧ 0 < K ∧ d^2/(256*K) ≤ 1 ∧ ∀ᶠ m : ℕ in atTop,
      ∃ E : Set ℝ, MeasurableSet E ∧ E ⊆ Ioc a b ∧ volume.real E < η ∧
        ∀ t ∈ Ioc a b \ E, d*m ≤ energy m t ∧ spatialCubic m t ≤ K*(m:ℝ)^2 := by
  let J := Ioc a b
  obtain ⟨d,hd,he⟩ := energy_cutoff ha hb hr (show 0 < η/3 by positivity)
  obtain ⟨G,hG,hGJ,hJG,A,hA,hc⟩ := hc (η/3) (by positivity)
  let K := 1 + d^2 + 12*A/η
  have hK : 0 < K := by dsimp [K]; positivity
  have hKa : 12*A/η < K := by dsimp [K]; linarith [sq_nonneg d]
  have hKη := (div_lt_iff₀ hη).mp hKa
  refine ⟨d,K,hd,hK,(div_le_one (by positivity)).mpr (by dsimp [K]; nlinarith only [sq_nonneg d,show 0 ≤ 12*A/η by positivity]),?_⟩
  filter_upwards [he,eventually_ge_atTop 1] with m hem hm
  let B := {t | K*(m:ℝ)^2 ≤ spatialCubic m t}
  let E₁ := J ∩ {t | energy m t < d*m}
  let E₂ := B ∩ G
  have hi : IntegrableOn (spatialCubic m) G :=
    (integrableOn_const (measure_ne_top_of_subset hGJ measure_Ioc_lt_top.ne) (C:=((4:ℝ)^m)^2)).mono'
      (measurable_spatialCubic m).aestronglyMeasurable
      (Eventually.of_forall fun t => by rw [Real.norm_eq_abs,abs_of_nonneg (spatialCubic_nonneg ..)]; exact spatialCubic_le ..)
  have hB : MeasurableSet B := measurableSet_le measurable_const (measurable_spatialCubic m)
  have hmark := mul_meas_ge_le_integral_of_nonneg (μ:=volume.restrict G)
    (Eventually.of_forall (spatialCubic_nonneg m)) hi (K*(m:ℝ)^2)
  have hmeas : (volume.restrict G).real B = volume.real E₂ := by rw [Measure.real,Measure.restrict_apply hB]; rfl
  change K*(m:ℝ)^2*(volume.restrict G).real B ≤ _ at hmark
  rw [hmeas] at hmark
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hfour : (1+(m:ℝ))^2 ≤ 4*(m:ℝ)^2 := by
    nlinarith only [sq_nonneg ((m:ℝ)-1),hm']
  have hh := hmark.trans ((hc m).trans (mul_le_mul_of_nonneg_left hfour hA.le))
  have hh' : K*volume.real E₂ ≤ 4*A := by
    apply (mul_le_mul_iff_left₀ (show 0 < (m:ℝ)^2 by positivity)).mp
    linarith only [hh]
  have h₂ : volume.real E₂ < η/3 := by
    apply (mul_lt_mul_iff_right₀ hK).mp
    linarith only [hh',hKη]
  let E := E₁ ∪ ((J \ G) ∪ E₂)
  refine ⟨E,(measurableSet_Ioc.inter (measurableSet_lt (measurable_energy_all m) measurable_const)).union
    ((measurableSet_Ioc.diff hG).union (hB.inter hG)),?_,?_,?_⟩
  · exact union_subset inter_subset_left (union_subset sdiff_subset (inter_subset_right.trans hGJ))
  · have hmu := measureReal_union_le (μ:=volume) E₁ ((J \ G) ∪ E₂)
    have hmu' := measureReal_union_le (μ:=volume) (J \ G) E₂
    change volume.real (E₁ ∪ ((J \ G) ∪ E₂)) < η
    linarith only [hmu,hmu',hem,hJG,h₂]
  · intro t ht
    have h₁ : t ∉ E₁ := fun h => ht.2 (Or.inl h)
    have hg : t ∈ G := by by_contra h; exact ht.2 (Or.inr (Or.inl ⟨ht.1,h⟩))
    exact ⟨le_of_not_gt (fun h => h₁ ⟨ht.1,h⟩),le_of_lt (lt_of_not_ge (fun h => ht.2 (Or.inr (Or.inr ⟨h,hg⟩))))⟩

end Favard
