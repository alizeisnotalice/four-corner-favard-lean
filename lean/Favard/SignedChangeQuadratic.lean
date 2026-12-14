import Favard.SignedChangeSummable

/-! Identifying the finite coefficient-weighted spatial second moment with
the quadratic form of the signed angular covariances. -/
noncomputable section
open MeasureTheory Set Filter
open scoped BigOperators
namespace Favard

set_option maxHeartbeats 1200000

private def changeNormBound (i : ℕ) : ℝ := (4:ℝ)^(i+1)+4^i

private theorem integrable_signedChange_product (i j : ℕ) (t : ℝ) :
    Integrable (fun x => signedChange i t x * signedChange j t x) :=
  (integrable_signedChange i t).mul_bdd (integrable_signedChange j t).aestronglyMeasurable
    (Eventually.of_forall (fun x => signedChange_norm_le j t x))

private theorem signedCovariance_bound_nonneg_slope (i j : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    |signedCovariance i j t| ≤ changeNormBound i*changeNormBound j := by
  have he : signedCovariance i j t = ∫ x in Icc (0:ℝ) 1, signedChange i t x * signedChange j t x := by
    rw [signedCovariance,← integral_indicator measurableSet_Icc]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro x
    by_cases hx : x ∈ Icc (0:ℝ) 1
    · simp [hx]
    · rw [indicator_of_notMem hx]
      change signedChange i t x * signedChange j t x = 0
      rw [signedChange_off_unit ht i hx,zero_mul]
  rw [he]
  refine abs_integral_le_integral_abs.trans ?_
  calc
    _ ≤ ∫ _x in Icc (0:ℝ) 1, changeNormBound i*changeNormBound j := by
      apply setIntegral_mono_on (integrable_signedChange_product i j t).abs.integrableOn
        (integrableOn_const measure_Icc_lt_top.ne) measurableSet_Icc
      intro x _
      rw [abs_mul]
      have hi : |signedChange i t x| ≤ changeNormBound i := by
        simpa only [changeNormBound,Real.norm_eq_abs] using signedChange_norm_le i t x
      have hj : |signedChange j t x| ≤ changeNormBound j := by
        simpa only [changeNormBound,Real.norm_eq_abs] using signedChange_norm_le j t x
      exact mul_le_mul hi hj (abs_nonneg _) ((abs_nonneg _).trans hi)
    _ = _ := by
      rw [setIntegral_const,Real.volume_real_Icc_of_le (by norm_num)]
      simp

/-- The finite square in the coefficient-weighted conclusion is exactly the
quadratic form of the angular covariance matrix on any chart subinterval. -/
theorem angularSignedChange_quadratic_identity (n : ℕ) (a : ℕ → ℝ) {b u v : ℝ}
    (hu : 0 ≤ u) (hv : v ≤ 1/4) {g : ℝ → ℝ} (hg : Measurable g)
    (hgI : ∀ p ∈ Ioc u v, |g p| ≤ 1) :
    (∫ p in Ioc u v, g p*(∫ x, (∑ i ∈ Finset.range n, a i*signedChange i (signedSlope p) x)^2))/b =
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, (a i*a j) * angularSignedCovariance i j b u v g := by
  have hs : Measurable signedSlope := by unfold signedSlope; fun_prop
  have ha (i j : ℕ) : IntegrableOn (fun p => g p*signedCovariance i j (signedSlope p)) (Ioc u v) := by
    refine Measure.integrableOn_of_bounded (M := changeNormBound i*changeNormBound j) measure_Ioc_lt_top.ne
      (hg.mul ((measurable_signedCovariance _ _).comp hs)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with p hp
    have hb := signedSlope_spec (hu.trans hp.1.le) (hp.2.trans hv)
    change ‖g p*signedCovariance i j (signedSlope p)‖ ≤ _
    rw [Real.norm_eq_abs,abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) (hgI _ hp)).trans ?_
    exact signedCovariance_bound_nonneg_slope i j (by linarith only [hb.1])
  have hEq (p : ℝ) :
      (∫ x, (∑ i ∈ Finset.range n, a i*signedChange i (signedSlope p) x)^2) =
        ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, (a i*a j)*signedCovariance i j (signedSlope p) := by
    unfold signedCovariance
    calc
      _ = ∫ x, ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
          (a i*a j)*(signedChange i (signedSlope p) x * signedChange j (signedSlope p) x) := by
        apply integral_congr_ae
        apply Eventually.of_forall
        intro x
        change (∑ i ∈ Finset.range n, a i*signedChange i (signedSlope p) x)^2 = _
        rw [pow_two,Finset.sum_mul]
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = _ := by
        rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ =>
          (integrable_signedChange_product i j _).const_mul _))]
        simp_rw [integral_finsetSum _ (fun j _ => (integrable_signedChange_product _ j _).const_mul _),integral_const_mul]
  calc
    _ = (∫ p in Ioc u v, ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
        (a i*a j)*(g p*signedCovariance i j (signedSlope p)))/b := by
      congr 1
      apply setIntegral_congr_fun measurableSet_Ioc
      intro p _
      change g p*(∫ x, _) = _
      rw [hEq]
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = _ := by
      rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => (ha i j).const_mul _))]
      simp_rw [integral_finsetSum _ (fun j _ => (ha _ j).const_mul _),integral_const_mul,Finset.sum_div]
      unfold angularSignedCovariance
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring

end Favard
