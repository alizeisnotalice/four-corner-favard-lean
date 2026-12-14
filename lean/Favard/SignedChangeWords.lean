import Favard.SignedChangeSegment

/-! Expanding the actual endpoint covariance over the globally active prefix
labels of a p shell. Spatial and angular sums are finite and preserve collisions. -/
set_option maxHeartbeats 900000
noncomputable section
open MeasureTheory Set Filter
namespace Favard

def changeWord (k i : ℕ) (p y : ℝ) :=
  signedChange 0 (signedSlope p) ((4:ℝ)^k*(y-prefixStart k i (signedSlope p)))

def changeWordPair (l m i j : ℕ) (p : ℝ) : ℝ :=
  ∫ y in Icc 0 (4*p), changeWord l i p y * changeWord m j p (4*p-y)

private theorem measurable_changeWord (k i : ℕ) :
    Measurable (fun v : ℝ × ℝ => changeWord k i v.1 v.2) := by
  have norm_measurable : Measurable normShift := by unfold normShift; fun_prop
  have shift_measurable (n : ℕ) : Measurable (prefixShift n) := by
    change Measurable (fun t : ℝ => prefixShift n t)
    simp only [prefixShift]
    split_ifs
    · exact measurable_const
    · exact norm_measurable
    · exact measurable_const.sub norm_measurable
    · exact measurable_const
  have hm (k i : ℕ) : Measurable (prefixStart k i) := by
    induction k generalizing i with
    | zero => exact measurable_const
    | succ k ih =>
      exact ((ih (i % 4^k)).add (shift_measurable (i / 4^k))).div_const 4
  have hs : Measurable (fun y : ℝ × ℝ => signedSlope y.1) := by unfold signedSlope; fun_prop
  have hre : Measurable (fun y : ℝ × ℝ => (4:ℝ)^k*(y.2-prefixStart k i (signedSlope y.1))) :=
    measurable_const.mul (measurable_snd.sub ((hm k i).comp hs))
  change Measurable ((fun v : ℝ × ℝ => signedChange 0 v.1 v.2) ∘
    (fun v : ℝ × ℝ => (signedSlope v.1,(4:ℝ)^k*(v.2-prefixStart k i (signedSlope v.1)))))
  exact (measurable_signedChange_joint 0).comp (hs.prodMk hre)

theorem signedEndpointPair_eq_words (l m : ℕ) {b p : ℝ} (hb : 0 < b) (hb' : b ≤ 1/8)
    (hp : p ∈ Icc b (2*b)) :
    signedEndpointPair l m (signedSlope p) =
      ∑ i ∈ shellChangeLabels l b, ∑ j ∈ shellChangeLabels m b, changeWordPair l m i j p := by
  classical
  have hs := signedSlope_spec (hb.le.trans hp.1) (show p ≤ 1/4 by linarith [hp.2])
  have hsub (k : ℕ) {y : ℝ} (hy : y ∈ Icc 0 (4*p)) :
      signedChange k (signedSlope p) y = ∑ i ∈ shellChangeLabels k b, changeWord k i p y := by
    rw [signedChange_prefix_sum]
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i hi hno
    by_contra! hne
    exact hno (Finset.mem_filter.mpr ⟨hi,p,hp,y,hy,hne⟩)
  have hi (k i : ℕ) : Integrable (changeWord k i p) :=
    ((integrable_signedChange 0 (signedSlope p)).comp_mul_left' (by positivity : (4:ℝ)^k ≠ 0)).comp_sub_right _
  have hpair (i j : ℕ) : Integrable (fun y => changeWord l i p y * changeWord m j p (4*p-y)) := by
    exact (hi l i).mul_bdd ((hi m j).comp_sub_left _).aestronglyMeasurable
      (Eventually.of_forall (fun y => signedChange_norm_le 0 _ ((4:ℝ)^m*(4*p-y-prefixStart m j (signedSlope p)))))
  unfold signedEndpointPair
  rw [hs.2.2]
  calc
    _ = ∫ y in Icc 0 (4*p), ∑ i ∈ shellChangeLabels l b, ∑ j ∈ shellChangeLabels m b,
          changeWord l i p y * changeWord m j p (4*p-y) := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro y hy
      change signedChange l (signedSlope p) y * signedChange m (signedSlope p) (4*p-y) = _
      rw [hsub l hy,hsub m ⟨by linarith [hy.2],by linarith [hy.1]⟩,Finset.sum_mul]
      simp only [Finset.mul_sum]
    _ = _ := by
      rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => (hpair i j).integrableOn))]
      simp_rw [integral_finsetSum _ (fun j _ => (hpair _ j).integrableOn),changeWordPair]

theorem measurable_changeWordPair (l m i j : ℕ) : Measurable (changeWordPair l m i j) := by
  let W := {v : ℝ × ℝ | v.2 ∈ Icc 0 (4*v.1)}
  have hW : MeasurableSet W := by
    change MeasurableSet ({v : ℝ × ℝ | 0 ≤ v.2} ∩ {v : ℝ × ℝ | v.2 ≤ 4*v.1})
    exact (measurableSet_le measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd (measurable_const.mul measurable_fst))
  let f := fun v : ℝ × ℝ => changeWord l i v.1 v.2 * changeWord m j v.1 (4*v.1-v.2)
  have hm : Measurable (fun v : ℝ × ℝ => (v.1,4*v.1-v.2)) :=
    measurable_fst.prodMk ((measurable_const.mul measurable_fst).sub measurable_snd)
  have hcomp : Measurable ((fun v : ℝ × ℝ => changeWord m j v.1 v.2) ∘
      (fun v : ℝ × ℝ => (v.1,4*v.1-v.2))) := (measurable_changeWord m j).comp hm
  have hf : Measurable f := (measurable_changeWord l i).mul hcomp
  have he (p : ℝ) : changeWordPair l m i j p = ∫ y, W.indicator f (p,y) := by
    rw [changeWordPair,← integral_indicator measurableSet_Icc]; rfl
  rw [show changeWordPair l m i j = (fun p => ∫ y, W.indicator f (p,y)) from funext he]
  exact (hf.indicator hW).stronglyMeasurable.integral_prod_right'.measurable

theorem changeWordPair_bound (l m i j : ℕ) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1/4) :
    |changeWordPair l m i j p| ≤ 25 := by
  have h (k i : ℕ) (y : ℝ) : |changeWord k i p y| ≤ 5 := by
    simpa [changeWord,Real.norm_eq_abs, show (4:ℝ)+1=5 by norm_num] using signedChange_norm_le 0 (signedSlope p)
      ((4:ℝ)^k*(y-prefixStart k i (signedSlope p)))
  refine abs_integral_le_integral_abs.trans ?_
  calc
    _ ≤ ∫ _y in Icc 0 (4*p), (25:ℝ) := by
      apply setIntegral_mono_of_nonneg (fun _ _ => abs_nonneg _) _
        (integrableOn_const measure_Icc_lt_top.ne)
      intro y _
      rw [abs_mul]
      nlinarith only [mul_le_mul (h l i y) (h m j (4*p-y)) (abs_nonneg _) (by norm_num : (0:ℝ)≤5)]
    _ ≤ _ := by rw [setIntegral_const,Real.volume_real_Icc_of_le (by positivity),smul_eq_mul]; linarith

theorem signedEndpointPair_angular_words (l m : ℕ) {b u v : ℝ} (hb : 0 < b) (hb' : b ≤ 1/8)
    (h₁ : b ≤ u) (h₂ : v ≤ 2*b) {g : ℝ → ℝ} (hg : Measurable g)
    (hgI : ∀ p ∈ Ioc u v, |g p| ≤ 1) :
    (∫ p in Ioc u v, g p*signedEndpointPair l m (signedSlope p)) =
      ∑ i ∈ shellChangeLabels l b, ∑ j ∈ shellChangeLabels m b,
        ∫ p in Ioc u v, g p*changeWordPair l m i j p := by
  have hi (i j : ℕ) : IntegrableOn (fun p => g p*changeWordPair l m i j p) (Ioc u v) := by
    apply Measure.integrableOn_of_bounded (M := 25) measure_Ioc_lt_top.ne
      (hg.mul (measurable_changeWordPair _ _ _ _)).aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with p hp
    change ‖g p * changeWordPair l m i j p‖ ≤ 25
    rw [Real.norm_eq_abs,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hgI _ hp)).trans
      (changeWordPair_bound _ _ _ _ (by linarith [hp.1]) (by linarith [hp.2]))
  calc
    _ = ∫ p in Ioc u v, ∑ i ∈ shellChangeLabels l b, ∑ j ∈ shellChangeLabels m b,
        g p*changeWordPair l m i j p := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro p hp
      change g p * signedEndpointPair l m (signedSlope p) = _
      rw [signedEndpointPair_eq_words _ _ hb hb' ⟨by linarith [hp.1],by linarith [hp.2]⟩]
      simp only [Finset.mul_sum]
    _ = _ := by
      rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
      simp_rw [integral_finsetSum _ (fun j _ => hi _ j)]

end Favard
