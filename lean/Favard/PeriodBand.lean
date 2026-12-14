import Favard.DigitFourier
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! Bounding integrated spectral mass on an interval by its one-period average. -/
noncomputable section
open MeasureTheory Complex
namespace Favard

theorem periodChar_periodic {T : ℝ} (hT : T ≠ 0) (q : ℤ) :
    Function.Periodic (periodChar T q) T := by
  intro s
  unfold periodChar
  rw [Complex.ofReal_add, mul_add, Complex.exp_add, charRate]
  rw [div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hT), Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem trigSum_periodic {α : Type*} [Fintype α] {T : ℝ} (hT : T ≠ 0) (q : α → ℤ) (v : α → ℂ) :
    Function.Periodic (trigSum T q v) T := by
  intro s
  simp only [trigSum, periodChar_periodic hT _ s]

theorem continuous_trigSum {α : Type*} [Fintype α] (T : ℝ) (q : α → ℤ) (v : α → ℂ) :
    Continuous (trigSum T q v) :=
  continuous_finsetSum _ fun _ _ => continuous_const.mul (continuous_periodChar _ _)

theorem continuous_digitFourier (j : ℕ) : Continuous (digitFourier j) := by
  rw [digitFourier_eq_period]
  exact continuous_trigSum _ _ _

theorem continuous_deriv_digitFourier (j : ℕ) : Continuous (deriv (digitFourier j)) := by
  rw [show deriv (digitFourier j) = _ from funext (fun s => (digitFourier_hasDerivAt j s).deriv)]
  exact continuous_trigSum _ _ _

theorem periodic_integral_le {f : ℝ → ℝ} {T S : ℝ} (hT : 0 < T) (hS : T ≤ S)
    (hf : Function.Periodic f T) (hc : Continuous f) (hp : ∀ x, 0 ≤ f x) (a : ℝ) :
    (∫ x in a..(a+S), f x) ≤ (2*S/T)*(∫ x in (0:ℝ)..T, f x) := by
  let m := ⌈S/T⌉₊
  have hm : S ≤ (m:ℝ)*T := (div_le_iff₀ hT).mp (Nat.le_ceil _)
  have hm' : (m:ℝ) ≤ 2*S/T := by
    have h := Nat.ceil_lt_add_one (div_nonneg (hT.le.trans hS) hT.le)
    have h' : 1 ≤ S/T := (one_le_div hT).mpr hS
    change (⌈S/T⌉₊ : ℝ) ≤ _
    linarith only [h,h',show 2*S/T = 2*(S/T) by ring]
  have hstep := hf.intervalIntegral_add_zsmul_eq (m:ℤ) a hc.intervalIntegrable
  simp only [zsmul_eq_mul, Int.cast_natCast, hf.intervalIntegral_add_eq a 0, zero_add] at hstep
  calc
    _ ≤ ∫ x in a..(a+(m:ℝ)*T), f x :=
      intervalIntegral.integral_mono_interval le_rfl (by linarith) (by linarith)
        (Filter.Eventually.of_forall hp) (hc.intervalIntegrable _ _)
    _ = _ := hstep
    _ ≤ _ := mul_le_mul_of_nonneg_right hm' (intervalIntegral.integral_nonneg_of_forall hT.le hp)

theorem digitFourier_band_energy (j : ℕ) {S : ℝ} (hS : (4:ℝ)^j ≤ S) (a : ℝ) :
    (∫ s in a..(a+S), ‖digitFourier j s‖^2) ≤ 2*S*(3/8:ℝ)^j ∧
    (∫ s in a..(a+S), ‖deriv (digitFourier j) s‖^2) ≤
      2*S*((2*Real.pi)^2 * (3/8:ℝ)^j) := by
  have hT : 0 < (4:ℝ)^j := by positivity
  have hf : Function.Periodic (digitFourier j) ((4:ℝ)^j) := by
    rw [digitFourier_eq_period]
    exact trigSum_periodic hT.ne' _ _
  have hd : Function.Periodic (deriv (digitFourier j)) ((4:ℝ)^j) := by
    rw [show deriv (digitFourier j) = _ from funext (fun s => (digitFourier_hasDerivAt j s).deriv)]
    exact trigSum_periodic hT.ne' _ _
  have h₁ := periodic_integral_le hT hS (fun s => congrArg (fun z : ℂ => ‖z‖^2) (hf s))
    ((continuous_digitFourier j).norm.pow 2) (fun s => sq_nonneg _) a
  have h₂ := periodic_integral_le hT hS (fun s => congrArg (fun z : ℂ => ‖z‖^2) (hd s))
    ((continuous_deriv_digitFourier j).norm.pow 2) (fun s => sq_nonneg _) a
  simp only [Pi.pow_apply] at h₁ h₂
  rw [digitFourier_period_energy] at h₁
  have hmul := mul_le_mul_of_nonneg_left (digitFourier_deriv_period_energy j)
    (div_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (hT.le.trans hS)) hT.le)
  constructor
  · exact h₁.trans_eq (by field_simp)
  · exact (h₂.trans hmul).trans_eq (by field_simp)

end Favard
