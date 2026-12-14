import Favard.LocalSplits

/-! Conditioning a weighted correlation on m digit pairs. The test is
frozen on the physical first word at its left endpoint. -/
noncomputable section
open MeasureTheory Set Filter Finset
open scoped NNReal
namespace Favard

theorem weightedCorr_succ (k : ℕ) (t c : ℝ) {g : ℝ → ℝ} (hg : Measurable g)
    (hb : ∀ x, |g x| ≤ 1) :
    weightedCorr (k+1) t c g = (1/4:ℝ) * ∑ u : Fin 4, ∑ v : Fin 4,
      weightedCorr k t (4*c+transferDigit (normShift t) u-transferDigit (normShift t) v)
        (cornerPull (transferDigit (normShift t) u) g) := by
  let d := transferDigit (normShift t)
  have hz (y : ℝ) : Z (k+1) t y = ∑ u : Fin 4, Z k t (4*y-d u) := by
    simp [Z_succ,d,transferDigit,Fin.sum_univ_succ,add_assoc]
  let f := fun (u v : Fin 4) y => Z k t y * Z k t (y+(4*c+d u-d v))
  have hrew (u v : Fin 4) (x : ℝ) : Z k t (4*x-d u)*Z k t (4*(x+c)-d v) = f u v (4*x-d u) := by
    unfold f
    rw [show 4*x-d u+(4*c+d u-d v) = 4*(x+c)-d v by ring]
  have hi (u v : Fin 4) : Integrable (fun x : ℝ => g x * f u v (4*x-d u)) :=
    (((corr_integrable k t (4*c+d u-d v)).comp_sub_right (d u)).comp_mul_left' (by norm_num)).bdd_mul
      hg.aestronglyMeasurable (Eventually.of_forall hb)
  change (∫ x, g x * (Z (k+1) t x*Z (k+1) t (x+c))) = _
  simp_rw [hz, Finset.sum_mul, Finset.mul_sum, hrew]
  rw [integral_finsetSum _ (fun u _ => integrable_finsetSum _ (fun v _ => hi u v))]
  simp_rw [integral_finsetSum _ (fun v _ => hi _ v), integral_weighted_affine, ← Finset.mul_sum]
  rfl

/-- Same pair recursion as the autocorrelation, ending with the first
word's spatial sample times an arbitrary residual scalar kernel. -/
def samplePairs : ℕ → ℝ → ℝ → (ℝ → ℝ) → (ℝ → ℝ) → ℝ
  | 0, _, c, g, f => g 0 * f c
  | m+1, t, c, g, f => (1/4:ℝ) * ∑ u : Fin 4, ∑ v : Fin 4,
      samplePairs m t (4*c+transferDigit (normShift t) u-transferDigit (normShift t) v)
        (cornerPull (transferDigit (normShift t) u) g) f

private theorem quarter_sum_abs {f h : Fin 4 → Fin 4 → ℝ}
    (hf : ∀ u v, |f u v| ≤ h u v) :
    |(1/4:ℝ) * ∑ u, ∑ v, f u v| ≤ (1/4:ℝ)*∑ u, ∑ v, h u v := by
  rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<1/4)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _ =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ => hf u v))

theorem samplePairs_sub (m : ℕ) (t c : ℝ) (g f h : ℝ → ℝ) :
    samplePairs m t c g f - samplePairs m t c g h =
      samplePairs m t c g (fun y => f y-h y) := by
  induction m generalizing c g with
  | zero => simp [samplePairs,mul_sub]
  | succ m ih =>
    simp only [samplePairs, ← mul_sub, ← Finset.sum_sub_distrib]
    simp_rw [ih]

theorem samplePairs_abs (m : ℕ) (t c : ℝ) {g : ℝ → ℝ} (hb : ∀ x, |g x| ≤ 1) (f : ℝ → ℝ) :
    |samplePairs m t c g f| ≤ (1/4:ℝ)^m *
      (((transfer (normShift t))^[m]) (fun x => |f x|)) c := by
  induction m generalizing c g with
  | zero =>
    simp only [samplePairs,pow_zero,one_mul,Function.iterate_zero_apply,abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hb _)
  | succ m ih =>
    unfold samplePairs
    refine (quarter_sum_abs (fun u v => ih _ (fun x => hb _) (g := cornerPull (transferDigit (normShift t) u) g))).trans_eq ?_
    simp_rw [← Finset.mul_sum]
    rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
    rfl

private theorem weightedCorr_sample_zero (l : ℕ) {t : ℝ} (ht : 0 ≤ t) (c : ℝ)
    {K : ℝ≥0} {g : ℝ → ℝ} (hL : LipschitzWith K g) (hb : ∀ x, |g x| ≤ 1) :
    |weightedCorr l t c g - g 0 * autocorrelation l t c| ≤ K * autocorrelation l t c := by
  let f := fun x : ℝ => Z l t x * Z l t (x+c)
  have hi : Integrable f := corr_integrable _ _ _
  have hgi : Integrable (fun x => g x * f x) := hi.bdd_mul hL.continuous.aestronglyMeasurable
    (Eventually.of_forall hb)
  have hconst : Integrable (fun x => g 0 * f x) := hi.const_mul _
  have hdif : Integrable (fun x => (g x-g 0)*f x) := by simp_rw [sub_mul]; exact hgi.sub hconst
  have he : weightedCorr l t c g - g 0*autocorrelation l t c = ∫ x, (g x-g 0)*f x := by
    simp_rw [sub_mul]
    rw [integral_sub hgi hconst, integral_const_mul]
    rfl
  rw [he]
  refine abs_integral_le_integral_abs.trans ?_
  calc
    _ ≤ ∫ x, (K:ℝ)*f x := by
      apply integral_mono hdif.abs (hi.const_mul _)
      intro x
      change |(g x-g 0)*f x| ≤ _
      rw [abs_mul,abs_of_nonneg (show 0 ≤ f x from mul_nonneg (Z_nonneg _ _ _) (Z_nonneg _ _ _))]
      by_cases hx : 0 < Z l t x
      · have hdom := Z_pos_subset l ht hx
        have h := hL.dist_le_mul x 0
        rw [Real.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg hdom.1] at h
        exact mul_le_mul_of_nonneg_right (h.trans (mul_le_of_le_one_right K.coe_nonneg hdom.2))
          (mul_nonneg (Z_nonneg _ _ _) (Z_nonneg _ _ _))
      · have hz := le_antisymm (not_lt.mp hx) (Z_nonneg l t x)
        simp [f,hz]
    _ = _ := integral_const_mul _ _

/-- Loss incurred on fixing the spatial test at the first word's left
endpoint through m revealed digits. The residual correlation remains exact. -/
theorem weightedCorr_freeze (m l : ℕ) {t : ℝ} (ht : 0 ≤ t) (c : ℝ) {K : ℝ≥0}
    {g : ℝ → ℝ} (hL : LipschitzWith K g) (hb : ∀ x, |g x| ≤ 1) :
    |weightedCorr (l+m) t c g - samplePairs m t c g (autocorrelation l t)| ≤
      ((K:ℝ)/(4:ℝ)^m) * autocorrelation (l+m) t c := by
  induction m generalizing c K g with
  | zero => simpa [samplePairs] using weightedCorr_sample_zero l ht c hL hb
  | succ m ih =>
    rw [Nat.add_succ, weightedCorr_succ _ _ _ hL.continuous.measurable hb, samplePairs,
      ← mul_sub, ← Finset.sum_sub_distrib]
    simp_rw [← Finset.sum_sub_distrib]
    refine (quarter_sum_abs (fun u v => ih _
      (cornerPull_lipschitz hL (transferDigit (normShift t) u)) (fun x => hb _))).trans_eq ?_
    simp_rw [← Finset.mul_sum]
    rw [autocorrelation_succ, transfer, pow_succ]
    simp only [NNReal.coe_div, NNReal.coe_ofNat]
    ring


end Favard
