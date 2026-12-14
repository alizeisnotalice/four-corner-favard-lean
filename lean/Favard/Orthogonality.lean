import Favard.DigitNorm
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Exact period integrals of the finite difference Fourier sums.
The integer frequencies are distinct, including the zero frequency. -/
noncomputable section
open MeasureTheory Complex Finset
open scoped ComplexConjugate
namespace Favard

def charRate (T : ℝ) (q : ℤ) : ℂ := (q : ℂ) * (2 * (Real.pi : ℂ) * I) / T
def periodChar (T : ℝ) (q : ℤ) (s : ℝ) : ℂ := Complex.exp (charRate T q * s)

theorem continuous_periodChar (T : ℝ) (q : ℤ) : Continuous (periodChar T q) := by
  unfold periodChar
  fun_prop

theorem integral_periodChar {T : ℝ} (hT : 0 < T) (q : ℤ) :
    (∫ s in (0:ℝ)..T, periodChar T q s) = if q = 0 then (T:ℂ) else 0 := by
  have hT' : (T:ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  by_cases hq : q = 0
  · subst q
    simp [periodChar, charRate, intervalIntegral.integral_const]
  · rw [ite_eq_right_iff.mpr fun h => (hq h).elim]
    have hq' : (q:ℂ) ≠ 0 := by exact_mod_cast hq
    have hp : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have h : charRate T q ≠ 0 := div_ne_zero (mul_ne_zero hq' (mul_ne_zero (mul_ne_zero (by norm_num) hp) Complex.I_ne_zero)) hT'
    unfold periodChar
    rw [integral_exp_mul_complex h, charRate, div_mul_cancel₀ _ hT',
      Complex.exp_int_mul_two_pi_mul_I]
    simp

theorem char_product (T : ℝ) (q r : ℤ) (s : ℝ) :
    periodChar T q s * conj (periodChar T r s) = periodChar T (q-r) s := by
  unfold periodChar charRate
  rw [← Complex.exp_conj, ← Complex.exp_add]
  push_cast
  congr 1
  simp [Complex.conj_ofReal]
  rw [show (starRingEnd ℂ) 2 = 2 by exact map_ofNat _ 2]
  ring

def trigSum {α : Type*} [Fintype α] (T : ℝ) (q : α → ℤ) (v : α → ℂ) (s : ℝ) : ℂ :=
  ∑ i, v i * periodChar T (q i) s

theorem trigSum_period_l2 {α : Type*} [Fintype α] {T : ℝ} (hT : 0 < T)
    {q : α → ℤ} (hinj : Function.Injective q) (v : α → ℂ) :
    (∫ s in (0:ℝ)..T, ‖trigSum T q v s‖^2) = T * ∑ i, ‖v i‖^2 := by
  classical
  have he (s : ℝ) : ((‖trigSum T q v s‖^2 : ℝ) : ℂ) =
      ∑ i, ∑ j, (v i * conj (v j)) * periodChar T (q i-q j) s := by
    rw [Complex.sq_norm, Complex.normSq_eq_conj_mul_self]
    simp only [trigSum, map_sum, map_mul, sum_mul, mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [← char_product]
    ring
  have hi (i j : α) : Continuous (fun s => (v i * conj (v j)) * periodChar T (q i-q j) s) :=
    continuous_const.mul (continuous_periodChar _ _)
  apply Complex.ofReal_injective
  rw [intervalIntegral.integral_of_le hT.le, ← integral_complex_ofReal]
  simp_rw [he]
  rw [← intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_finsetSum (s := univ)
    (fun i _ => (continuous_finsetSum _ fun j _ => hi i j).intervalIntegrable 0 T)]
  simp_rw [intervalIntegral.integral_finsetSum (s := univ) (fun j _ => (hi _ j).intervalIntegrable 0 T),
    intervalIntegral.integral_const_mul, integral_periodChar hT]
  push_cast
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [sub_eq_zero, hinj.eq_iff, mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true]
  rw [← Complex.ofReal_pow, Complex.sq_norm, Complex.normSq_eq_conj_mul_self]
  ring

end Favard
