import Favard.SignedChangeAncestor
import Mathlib.MeasureTheory.Integral.Prod

/-! Uniform angular summability of the ancestor part, with the prescribed shell
divisor and any bounded measurable angular weight. -/
noncomputable section
open MeasureTheory Set Filter
namespace Favard

theorem measurable_Z_joint (n : ℕ) : Measurable (fun z : ℝ × ℝ => Z n z.1 z.2) := by
  induction n with
  | zero => exact (measurable_const.indicator measurableSet_Icc).comp measurable_snd
  | succ n ih =>
    have h (a : ℝ × ℝ → ℝ) (ha : Measurable a) :
        Measurable (fun z : ℝ × ℝ => Z n z.1 (a z)) := ih.comp (measurable_fst.prodMk ha)
    simp only [Z_succ]
    apply Measurable.add
    · apply Measurable.add
      · apply Measurable.add
        · apply h; fun_prop
        · apply h; unfold normShift; fun_prop
      · apply h; unfold normShift; fun_prop
    · apply h; fun_prop

theorem measurable_signedChange_joint (n : ℕ) :
    Measurable (fun z : ℝ × ℝ => signedChange n z.1 z.2) :=
  (measurable_Z_joint (n+1)).sub (measurable_Z_joint n)

theorem measurable_signedCovariance (i j : ℕ) : Measurable (signedCovariance i j) :=
  ((measurable_signedChange_joint i).mul
    (measurable_signedChange_joint j)).stronglyMeasurable.integral_prod_right'.measurable

theorem measurable_signedAncestor (d : ℕ) : Measurable (signedAncestor d) := by
  cases d with
  | zero => unfold signedAncestor tilt; fun_prop
  | succ d =>
    let S := {z : ℝ × ℝ | z.2 ∈ Icc 0 (4*tilt z.1)}
    have hS : MeasurableSet S := by
      change MeasurableSet ({z : ℝ × ℝ | 0 ≤ z.2} ∩ {z : ℝ × ℝ | z.2 ≤ 4*tilt z.1})
      apply MeasurableSet.inter
      · exact measurableSet_le measurable_const measurable_snd
      · apply measurableSet_le measurable_snd
        unfold tilt
        fun_prop
    let H := S.indicator (fun z : ℝ × ℝ => signedChange d z.1 z.2)
    have hH : Measurable H := (measurable_signedChange_joint d).indicator hS
    have he (t : ℝ) : signedAncestor (d+1) t = (1/2:ℝ)*∫ x, H (t,x) := by
      rw [signedAncestor,← integral_indicator measurableSet_Icc]
      rfl
    simp_rw [show signedAncestor (d+1) = fun t => (1/2:ℝ)*∫ x, H (t,x) from funext he]
    exact measurable_const.mul hH.stronglyMeasurable.integral_prod_right'.measurable

theorem signedAncestor_summable {t : ℝ} (hl : 1/2 ≤ t) (hu : t ≤ 1) :
    Summable (fun d : ℕ => |signedAncestor (d+1) t|) ∧
      ∑' d : ℕ, |signedAncestor (d+1) t| ≤ 16*(tilt t)^2 := by
  have H := fun N => signedAncestor_sum_le N hl hu
  exact ⟨summable_of_sum_range_le (fun _ => abs_nonneg _) H,
    Real.tsum_le_of_sum_range_le (fun _ => abs_nonneg _) H⟩

private theorem ancestor_term_le (d : ℕ) {t : ℝ} (hl : 1/2 ≤ t) (hu : t ≤ 1) :
    |signedAncestor (d+1) t| ≤ 16*(tilt t)^2 :=
  (Finset.single_le_sum (f := fun j => |signedAncestor (j+1) t|) (fun _ _ => abs_nonneg _)
    (Finset.self_mem_range_succ d)).trans (signedAncestor_sum_le _ hl hu)

/-- Original divisor b is retained even when [u,v] is a strict subinterval. -/
theorem signedAncestor_angular_sum (N : ℕ) {u v b P : ℝ} (hb : 0 < b)
    (huv : u ≤ v) (hlen : v-u ≤ b) {slope g : ℝ → ℝ} (hs : Measurable slope)
    (hg : Measurable g) (hsI : ∀ y ∈ Ioc u v, 1/2 ≤ slope y ∧ slope y ≤ 1)
    (hP : ∀ y ∈ Ioc u v, tilt (slope y) ≤ P) (hgI : ∀ y ∈ Ioc u v, |g y| ≤ 1) :
    ∑ d ∈ Finset.range N, |(∫ y in Ioc u v, g y*signedAncestor (d+1) (slope y))/b|
      ≤ 16*P^2 := by
  let f (d : ℕ) (y : ℝ) := g y*signedAncestor (d+1) (slope y)
  have hbound (y : ℝ) (hy : y ∈ Ioc u v) : (tilt (slope y))^2 ≤ P^2 := by
    have hlo := (hsI _ hy).1
    have hp : 0 ≤ tilt (slope y) := div_nonneg (by linarith) (by linarith)
    exact pow_le_pow_left₀ hp (hP _ hy) 2
  have hfa (d : ℕ) (y : ℝ) (hy : y ∈ Ioc u v) : |f d y| ≤ |signedAncestor (d+1) (slope y)| := by
    unfold f
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hgI y hy)
  have hi (d : ℕ) : IntegrableOn (f d) (Ioc u v) := by
    apply Measure.integrableOn_of_bounded (M := 16*P^2) measure_Ioc_lt_top.ne
      (hg.mul ((measurable_signedAncestor _).comp hs)).aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with y hy
    exact (hfa _ _ hy).trans ((ancestor_term_le d (hsI _ hy).1 (hsI _ hy).2).trans
      (mul_le_mul_of_nonneg_left (hbound _ hy) (by norm_num)))
  change ∑ d ∈ Finset.range N, |(∫ y in Ioc u v, f d y)/b| ≤ _
  simp_rw [abs_div,abs_of_pos hb]
  rw [← Finset.sum_div, div_le_iff₀ hb]
  calc
    _ ≤ ∑ d ∈ Finset.range N, ∫ y in Ioc u v, |f d y| :=
      Finset.sum_le_sum fun _ _ => abs_integral_le_integral_abs
    _ = ∫ y in Ioc u v, ∑ d ∈ Finset.range N, |f d y| :=
      (integral_finsetSum _ (fun d _ => (hi d).abs)).symm
    _ ≤ ∫ _y in Ioc u v, 16*P^2 := by
      apply integral_mono_ae (integrable_finsetSum _ (fun d _ => (hi d).abs))
        (integrableOn_const measure_Ioc_lt_top.ne)
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with y hy
      exact (Finset.sum_le_sum (fun d _ => hfa d y hy)).trans
        ((signedAncestor_sum_le N (hsI _ hy).1 (hsI _ hy).2).trans
        (mul_le_mul_of_nonneg_left (hbound _ hy) (by norm_num)))
    _ ≤ _ := by
      rw [setIntegral_const,Real.volume_real_Ioc_of_le huv,smul_eq_mul,mul_comm]
      exact mul_le_mul_of_nonneg_left hlen (by positivity)

/-- Inverse of the physical tilt on the usual near-tiling p chart. -/
def signedSlope (p : ℝ) : ℝ := (1/2+p)/(1-p)

theorem signedSlope_spec {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1/4) :
    1/2 ≤ signedSlope p ∧ signedSlope p ≤ 1 ∧ tilt (signedSlope p) = p := by
  have h : 0 < 1-p := by linarith
  have h₁ : 1/2 ≤ signedSlope p := (le_div_iff₀ h).mpr (by linarith)
  have h₂ : signedSlope p ≤ 1 := (div_le_iff₀ h).mpr (by linarith)
  refine ⟨h₁,h₂,?_⟩
  have hh : 0 < 1+signedSlope p := by linarith
  apply (div_eq_iff hh.ne').mpr
  unfold signedSlope
  field_simp
  ring

/-- Signed-increments (1), ancestor contribution, with a bounded measurable
weight on an arbitrary subinterval of the uniform p-shell. -/
theorem signedAncestor_p_shell (N : ℕ) {b u v : ℝ} (hb : 0 < b) (hb' : b ≤ 1/8)
    (hu : b ≤ u) (huv : u ≤ v) (hv : v ≤ 2*b) {g : ℝ → ℝ} (hg : Measurable g)
    (hgI : ∀ p ∈ Ioc u v, |g p| ≤ 1) :
    ∑ d ∈ Finset.range N, |(∫ p in Ioc u v, g p*signedAncestor (d+1) (signedSlope p))/b|
      ≤ 64*b^2 := by
  have hs (p : ℝ) (hp : p ∈ Ioc u v) := signedSlope_spec
    (show 0 ≤ p by linarith [hp.1]) (show p ≤ 1/4 by linarith [hp.2])
  have H := signedAncestor_angular_sum N hb huv (by linarith) (slope := signedSlope) (P := 2*b)
    (by unfold signedSlope; fun_prop) hg (fun p hp => ⟨(hs p hp).1,(hs p hp).2.1⟩)
    (fun p hp => (hs p hp).2.2.le.trans (hp.2.trans hv)) hgI
  linarith only [H]

/-- Physical h-shell version. The angular measure is exactly dh/a. -/
theorem signedAncestor_h_shell (N : ℕ) {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1/4)
    {g : ℝ → ℝ} (hg : Measurable g) (hgI : ∀ h ∈ Ioc a (2*a), |g h| ≤ 1) :
    ∑ d ∈ Finset.range N, |(∫ h in Ioc a (2*a), g h*signedAncestor (d+1) (1/2+h))/a|
      ≤ 64*a^2 := by
  have hh (h : ℝ) (hm : h ∈ Ioc a (2*a)) : 0 ≤ h := by linarith [hm.1]
  have hT (h : ℝ) (hm : h ∈ Ioc a (2*a)) : tilt (1/2+h) ≤ 2*a := by
    have hpos := hh h hm
    unfold tilt
    apply (div_le_iff₀ (by linarith)).mpr
    nlinarith [hm.2,mul_nonneg ha.le hpos]
  have H := signedAncestor_angular_sum N ha (u := a) (v := 2*a) (by linarith) (by linarith)
    (slope := fun h => 1/2+h) (P := 2*a) (by fun_prop) hg
    (fun h hm => ⟨by linarith [hh h hm],by linarith [hm.2]⟩) hT hgI
  linarith only [H]

theorem changeShell_h_energy_bound (k : ℕ) {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1/4) :
    (∫ h in a..2*a, energy k (1/2+h))/a ≤ 1+1568*(k:ℝ)*a := by
  rw [intervalIntegral.integral_comp_add_left]
  exact changeShell_energy_bound k ha ha'

/-- The exact early-block variance averaged with the physical measure in
block-variance (4). -/
theorem changeBlock_h_shell_early (k L : ℕ) {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1/4)
    (hcut : 8*a ≤ (1/4:ℝ)^(k+L-1)) :
    (∫ h in a..2*a, ∫ x, (Z (k+L) (1/2+h) x-Z k (1/2+h) x)^2)/a =
      2*L*((∫ h in a..2*a, tilt (1/2+h))/a) := by
  have he (h : ℝ) (hh : h ∈ uIcc a (2*a)) :
      (∫ x, (Z (k+L) (1/2+h) x-Z k (1/2+h) x)^2) = 2*L*tilt (1/2+h) := by
    rw [uIcc_of_le (by linarith)] at hh
    have hp : tilt (1/2+h) ≤ 2*a := by
      unfold tilt
      apply (div_le_iff₀ (by linarith [hh.1])).mpr
      nlinarith [hh.2,mul_nonneg ha.le (ha.le.trans hh.1)]
    exact change_block_variance_before_interaction _ _ (by linarith [hh.1]) (by linarith [hh.2])
      ((show 4*tilt (1/2+h) ≤ 8*a by linarith).trans hcut)
  rw [intervalIntegral.integral_congr he,intervalIntegral.integral_const_mul]
  ring

end Favard
