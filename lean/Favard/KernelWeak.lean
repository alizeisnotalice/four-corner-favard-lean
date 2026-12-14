import Favard.KernelDigits
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Testing the triangle kernel by an affine change of variables. -/

noncomputable section
open MeasureTheory Set
open scoped NNReal
namespace Favard

private theorem tent_eq_zero_of_abs_ge_one {x : ℝ} (hx : 1 ≤ |x|) : tent x = 0 :=
  max_eq_right (sub_nonpos.mpr hx)

private theorem continuous_tent_kernel : Continuous tent :=
  (continuous_const.sub continuous_id.abs).max continuous_const

private theorem compactSupport_tent : HasCompactSupport tent := by
  refine HasCompactSupport.intro (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) ?_
  intro x hx
  exact tent_eq_zero_of_abs_ge_one (le_of_not_ge fun h => hx (abs_le.mp h))

private theorem integrable_tent_mul {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable (fun x => tent x * f x) :=
  (continuous_tent_kernel.mul hf).integrable_of_hasCompactSupport compactSupport_tent.mul_right

/-- The tent is normalized to have unit mass. -/
theorem integral_tent_eq_one : (∫ x, tent x) = 1 := by
  have hz (x : ℝ) (hx : x ∉ Icc (-1 : ℝ) 1) : tent x = 0 := by
    exact tent_eq_zero_of_abs_ge_one (le_of_not_ge fun h => hx (abs_le.mp h))
  have h₁ : (∫ x in (-1 : ℝ)..0, tent x) = 1 / 2 := by
    calc
      _ = ∫ x in (-1 : ℝ)..0, 1 + x := by
        refine intervalIntegral.integral_congr fun x hx => ?_
        rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at hx
        rw [tent, abs_of_nonpos hx.2, sub_neg_eq_add, max_eq_left (by linarith [hx.1])]
      _ = _ := by
        have hi : IntervalIntegrable (fun x : ℝ => x) volume (-1) 0 :=
          continuous_id.intervalIntegrable (-1) 0
        rw [intervalIntegral.integral_add
          ((continuous_const (y := (1 : ℝ))).intervalIntegrable (-1) 0) hi,
          integral_one, integral_id]
        norm_num
  have h₂ : (∫ x in (0 : ℝ)..1, tent x) = 1 / 2 := by
    calc
      _ = ∫ x in (0 : ℝ)..1, 1 - x := by
        refine intervalIntegral.integral_congr fun x hx => ?_
        rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
        rw [tent, abs_of_nonneg hx.1, max_eq_left (by linarith [hx.2])]
      _ = _ := by
        have hi : IntervalIntegrable (fun x : ℝ => x) volume 0 1 :=
          continuous_id.intervalIntegrable 0 1
        rw [intervalIntegral.integral_sub
          ((continuous_const (y := (1 : ℝ))).intervalIntegrable 0 1) hi,
          integral_one, integral_id]
        norm_num
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    ← intervalIntegral.integral_add_adjacent_intervals
      (continuous_tent_kernel.intervalIntegrable (-1) 0) (continuous_tent_kernel.intervalIntegrable 0 1), h₁, h₂]
  norm_num

private theorem affine_tent_integrand (g : ℝ → ℝ) (a : ℝ) {q r : ℝ}
    (hq : q ≠ 0) (hr : r ≠ 0) (z : ℝ) :
    g z * tent ((a-q*z)/r) =
      (fun x => tent x * g ((a-r*x)/q)) (-(q/r)*z - -(a/r)) := by
  have hx : -(q/r)*z - -(a/r) = (a-q*z)/r := by ring
  rw [hx]
  have hy : (a-r*((a-q*z)/r))/q = z := by field_simp; ring
  simp only [hy, mul_comm]

private theorem integrable_affine_tent (g : ℝ → ℝ) (hg : Continuous g) (a : ℝ) {q r : ℝ}
    (hq : 0 < q) (hr : 0 < r) : Integrable (fun z => g z * tent ((a-q*z)/r)) := by
  have hc : Continuous (fun x : ℝ => (a-r*x)/q) := by fun_prop
  have h := integrable_tent_mul (hg.comp hc)
  have hs := (h.comp_sub_right (-(a/r))).comp_mul_left' (R := -(q/r))
    (neg_ne_zero.mpr (div_ne_zero hq.ne' hr.ne'))
  simpa only [affine_tent_integrand g a hq.ne' hr.ne', Function.comp_apply] using hs

private theorem integral_affine_tent (g : ℝ → ℝ) (a : ℝ) {q r : ℝ}
    (hq : 0 < q) (hr : 0 < r) :
    (∫ z, g z * tent ((a-q*z)/r)) = (r/q) * ∫ x, tent x * g ((a-r*x)/q) := by
  let F (x : ℝ) := tent x * g ((a-r*x)/q)
  simp_rw [affine_tent_integrand g a hq.ne' hr.ne']
  change (∫ z, F (-(q/r)*z - -(a/r))) = (r/q) * ∫ x, F x
  rw [Measure.integral_comp_mul_left (fun x => F (x - -(a/r))), integral_sub_right_eq_self,
    smul_eq_mul, abs_inv, abs_neg, abs_of_pos (div_pos hq hr), inv_div]

private theorem kernel_prefix_sum_ge_four {k : ℕ} (a b : DifferenceWord k) :
    4 ≤ kernelA a + kernelB b := by
  linarith [(kernelA_mem_Icc a).1, (kernelB_mem_Icc b).1, kernelScale_pos k]

/-- At every finite depth the angular kernel is continuous. -/
theorem continuous_triangleKernel (k : ℕ) : Continuous (triangleKernel k) := by
  unfold triangleKernel kernelAverage
  exact continuous_const.mul (continuous_const.mul (continuous_finsetSum _ fun a _ =>
    continuous_finsetSum _ fun b _ => continuous_tent_kernel.comp (by fun_prop)))

/-- A continuous test times the angular kernel is integrable on the real line. -/
theorem integrable_triangleKernel_mul (k : ℕ) {g : ℝ → ℝ} (hg : Continuous g) :
    Integrable (fun z => g z * triangleKernel k z) := by
  have hs : HasCompactSupport (triangleKernel k) := by
    refine HasCompactSupport.intro (isCompact_Icc (a := (1/3 : ℝ)) (b := 2/3)) ?_
    intro z hz
    by_cases hl : z ≤ 1/3
    · exact triangleKernel_eq_zero (Or.inl hl)
    · exact triangleKernel_eq_zero (Or.inr (le_of_not_ge fun hu => hz ⟨le_of_not_ge hl, hu⟩))
  exact (hg.mul (continuous_triangleKernel k)).integrable_of_hasCompactSupport hs.mul_left

/-- Change of variables in the finite triangle kernel against a continuous test function. -/
theorem integral_triangleKernel_mul (k : ℕ) {g : ℝ → ℝ} (hg : Continuous g) :
    (∫ z, g z * triangleKernel k z) = (1/4 : ℝ) * kernelAverage k
      (fun a b => (∫ x, tent x * g ((a-kernelScale k*x)/(a+b))) / (a+b)) := by
  let r := kernelScale k
  have hr : 0 < r := kernelScale_pos k
  let term (a b : DifferenceWord k) (z : ℝ) :=
    g z * tent ((kernelA a - (kernelA a + kernelB b)*z)/r)
  let F (a b : DifferenceWord k) :=
    (∫ x, tent x * g ((kernelA a-r*x)/(kernelA a+kernelB b))) / (kernelA a+kernelB b)
  have hpos (a b : DifferenceWord k) : 0 < kernelA a + kernelB b := by
    linarith [kernel_prefix_sum_ge_four a b]
  have hint (a b : DifferenceWord k) : Integrable (term a b) :=
    integrable_affine_tent g hg (kernelA a) (hpos a b) hr
  have hpoint (z : ℝ) : g z * triangleKernel k z =
      (1/(4*r))*r^2 * ∑ a : DifferenceWord k, ∑ b : DifferenceWord k, term a b z := by
    unfold triangleKernel kernelAverage
    rw [show ∀ c d e : ℝ, g z * (c * (d*e)) = (c*d)*(g z*e) by intros; ring]
    simp only [term, r, Finset.mul_sum]
  have hterm (a b : DifferenceWord k) : (∫ z, term a b z) = r * F a b := by
    unfold term F
    rw [integral_affine_tent g (kernelA a) (hpos a b) hr]
    ring
  have hsum (a : DifferenceWord k) :
      (∫ z, ∑ b : DifferenceWord k, term a b z) = ∑ b : DifferenceWord k, r * F a b := by
    rw [integral_finsetSum _ (fun b _ => hint a b)]
    simp_rw [hterm]
  simp_rw [hpoint]
  rw [integral_const_mul, integral_finsetSum _ (fun a _ => integrable_finsetSum _ (fun b _ => hint a b))]
  simp_rw [hsum, ← Finset.mul_sum]
  change (1/(4*r))*r^2 * (r * ∑ a : DifferenceWord k, ∑ b : DifferenceWord k, F a b) =
    (1/4)* (r^2 * ∑ a : DifferenceWord k, ∑ b : DifferenceWord k, F a b)
  field_simp [hr.ne']

/-- The total mass of the finite angular kernel. -/
theorem integral_triangleKernel (k : ℕ) :
    (∫ z, triangleKernel k z) = (1/4 : ℝ) * kernelAverage k (fun a b => 1 / (a+b)) := by
  simpa only [one_mul, mul_one, integral_tent_eq_one] using
    integral_triangleKernel_mul k (continuous_const (y := (1 : ℝ)))

private theorem abs_tent_integral_sub_lipschitz {g : ℝ → ℝ} {L : ℝ≥0}
    (hg : LipschitzWith L g) (a : ℝ) {q r : ℝ} (hq : 0 < q) (hr : 0 < r) :
    |(∫ x, tent x * g ((a-r*x)/q)) - g (a/q)| ≤ L * r / q := by
  let f (x : ℝ) := tent x * (g ((a-r*x)/q) - g (a/q))
  have hc : Continuous (fun x : ℝ => (a-r*x)/q) := by fun_prop
  have hint : Integrable f := integrable_tent_mul ((hg.continuous.comp hc).sub continuous_const)
  have hpoint (x : ℝ) : ‖f x‖ ≤ (L*r/q) * tent x := by
    by_cases hx : |x| ≤ 1
    · have hd := hg.dist_le_mul ((a-r*x)/q) (a/q)
      rw [Real.dist_eq, Real.dist_eq, show (a-r*x)/q - a/q = -(r/q)*x by ring,
        abs_mul, abs_neg, abs_of_pos (div_pos hr hq)] at hd
      have hmul : (r/q)*|x| ≤ r/q := mul_le_of_le_one_right (div_pos hr hq).le hx
      have htest : |g ((a-r*x)/q) - g (a/q)| ≤ L*r/q :=
        (hd.trans (mul_le_mul_of_nonneg_left hmul L.coe_nonneg)).trans_eq (mul_div_assoc _ _ _).symm
      have hnonneg : 0 ≤ tent x := le_max_right _ _
      simp only [Real.norm_eq_abs, f, abs_mul, abs_of_nonneg hnonneg]
      rw [mul_comm (tent x)]
      exact mul_le_mul_of_nonneg_right htest hnonneg
    · simp only [f, tent_eq_zero_of_abs_ge_one (le_of_not_ge hx), zero_mul, norm_zero, mul_zero, le_rfl]
  have h : ‖∫ x, f x‖ ≤ ∫ x, (L*r/q) * tent x :=
    (norm_integral_le_integral_norm f).trans
      (integral_mono hint.norm ((continuous_tent_kernel.integrable_of_hasCompactSupport
        compactSupport_tent).const_mul _) hpoint)
  have he : (∫ x, f x) = (∫ x, tent x * g ((a-r*x)/q)) - g (a/q) := by
    simp only [f, mul_sub]
    have h₁ : Integrable (fun x => tent x * g ((a-r*x)/q)) :=
      integrable_tent_mul (hg.continuous.comp hc)
    have h₂ : Integrable (fun x => tent x * g (a/q)) := integrable_tent_mul continuous_const
    rw [integral_sub h₁ h₂, integral_mul_const, integral_tent_eq_one, one_mul]
  rwa [he, Real.norm_eq_abs, integral_const_mul, integral_tent_eq_one, mul_one] at h

private theorem abs_kernelAverage_le (k : ℕ) {f : ℝ → ℝ → ℝ} {C : ℝ}
    (h : ∀ a b : DifferenceWord k, |f (kernelA a) (kernelB b)| ≤ C) : |kernelAverage k f| ≤ C := by
  let p := (kernelScale k)^2
  have hp : 0 ≤ p := sq_nonneg _
  have habs : |∑ a : DifferenceWord k, ∑ b : DifferenceWord k, f (kernelA a) (kernelB b)| ≤
      ∑ a : DifferenceWord k, ∑ b : DifferenceWord k, |f (kernelA a) (kernelB b)| :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
  have hsum : (∑ a : DifferenceWord k, ∑ b : DifferenceWord k, |f (kernelA a) (kernelB b)|) ≤
      ∑ _ : DifferenceWord k, ∑ _ : DifferenceWord k, C :=
    Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => h a b
  have hconst : p * (∑ _ : DifferenceWord k, ∑ _ : DifferenceWord k, C) = C := by
    calc
      _ = (p * (∑ _ : DifferenceWord k, ∑ _ : DifferenceWord k, (1 : ℝ))) * C := by
        rw [mul_assoc]
        simp only [Finset.sum_mul, one_mul]
      _ = C := by change kernelAverage k (fun _ _ => 1) * C = C; rw [kernelAverage_one, one_mul]
  change |p * _| ≤ C
  rw [abs_mul, abs_of_nonneg hp]
  exact (mul_le_mul_of_nonneg_left (habs.trans hsum) hp).trans_eq hconst

/-- Replacing each triangle by its center costs at most `L * 4⁻ᵏ / 64`. -/
theorem abs_integral_triangleKernel_sub_atomic_le (k : ℕ) {g : ℝ → ℝ} {L : ℝ≥0}
    (hg : LipschitzWith L g) :
    |(∫ z, g z * triangleKernel k z) -
      (1/4 : ℝ) * kernelAverage k (fun a b => g (a/(a+b)) / (a+b))| ≤
        L * kernelScale k / 64 := by
  rw [integral_triangleKernel_mul k hg.continuous, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1/4)]
  let f (a b : ℝ) := (∫ x, tent x * g ((a-kernelScale k*x)/(a+b))) / (a+b) - g (a/(a+b)) / (a+b)
  have he : kernelAverage k (fun a b => (∫ x, tent x * g ((a-kernelScale k*x)/(a+b))) / (a+b)) -
      kernelAverage k (fun a b => g (a/(a+b)) / (a+b)) = kernelAverage k f := by
    simp only [kernelAverage, f, Finset.sum_sub_distrib, mul_sub]
  rw [he]
  have hterm (a b : DifferenceWord k) : |f (kernelA a) (kernelB b)| ≤ L * kernelScale k / 16 := by
    let q := kernelA a + kernelB b
    have hq4 : 4 ≤ q := kernel_prefix_sum_ge_four a b
    have hq : 0 < q := by linarith
    have hr := kernelScale_pos k
    have h := abs_tent_integral_sub_lipschitz hg (kernelA a) hq hr
    have hsq : 16 ≤ q*q := by nlinarith [sq_nonneg (q-4)]
    unfold f
    rw [← sub_div, abs_div, abs_of_pos hq]
    exact ((div_le_div_of_nonneg_right h hq.le).trans_eq (div_div _ _ _)).trans
      (div_le_div_of_nonneg_left (mul_nonneg L.coe_nonneg hr.le) (by norm_num) hsq)
  have h := mul_le_mul_of_nonneg_left (abs_kernelAverage_le k hterm) (by norm_num : (0 : ℝ) ≤ 1/4)
  exact h.trans_eq (by ring)

end Favard
