import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Favard.DualPower17Rounding
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Favard.DualPower17

private theorem sqrt_scale {C r v : ℕ} (hC : 0 < C) (h : C*r ≤ v^2) :
    Real.sqrt ((r:ℝ)/C) ≤ (v:ℝ)/C := by
  have hC' : (0:ℝ) < C := by exact_mod_cast hC
  apply (Real.sqrt_le_left (by positivity)).2
  calc
    (r:ℝ)/C = ((C:ℝ)*r)/(C:ℝ)^2 := by field_simp
    _ ≤ (v:ℝ)^2/(C:ℝ)^2 := by gcongr; exact_mod_cast h
    _ = ((v:ℝ)/C)^2 := by rw [div_pow]

private theorem mul_scale (r v : ℕ) {C : ℕ} (hC : 0 < C) :
    ((r:ℝ)/C)*((v:ℝ)/C) ≤ (ceilDiv (r*v) C : ℝ)/C := by
  have hC' : (0:ℝ) < C := by exact_mod_cast hC
  have hh : (r:ℝ)*v ≤ (C:ℝ)*ceilDiv (r*v) C := by exact_mod_cast le_mul_ceilDiv (r*v) hC
  calc
    ((r:ℝ)/C)*((v:ℝ)/C) = ((r:ℝ)*v)/(C:ℝ)^2 := by rw [pow_two, mul_div_mul_comm]
    _ ≤ ((C:ℝ)*ceilDiv (r*v) C)/(C:ℝ)^2 := by gcongr
    _ = (ceilDiv (r*v) C : ℝ)/C := by field_simp

theorem pow25_8_le {C : ℕ} (hC : 0 < C) (r : ℕ) :
    ((r:ℝ)/C) ^ (25/8:ℝ) ≤ (upper25_8 C r:ℝ)/C := by
  let a : ℝ := (r:ℝ)/C
  have ha : 0 ≤ a := by positivity
  let s := sqrtUp (C*r)
  let t := sqrtUp (C*s)
  let v := sqrtUp (C*t)
  have hs : Real.sqrt a ≤ (s:ℝ)/C := sqrt_scale hC (sqrtUp_le_sq _)
  have ht : Real.sqrt (Real.sqrt a) ≤ (t:ℝ)/C :=
    (Real.sqrt_le_sqrt hs).trans (sqrt_scale hC (sqrtUp_le_sq _))
  have hv : Real.sqrt (Real.sqrt (Real.sqrt a)) ≤ (v:ℝ)/C :=
    (Real.sqrt_le_sqrt ht).trans (sqrt_scale hC (sqrtUp_le_sq _))
  have he : a ^ (25/8:ℝ) = a * (a * (a * Real.sqrt (Real.sqrt (Real.sqrt a)))) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
      ← Real.rpow_mul ha, ← Real.rpow_mul ha]
    rw [show ((1/2:ℝ)*(1/2)*(1/2)) = 1/8 by norm_num,
      show (25/8:ℝ) = 1+(1+(1+1/8)) by norm_num,
      Real.rpow_one_add' ha (by norm_num), Real.rpow_one_add' ha (by norm_num),
      Real.rpow_one_add' ha (by norm_num)]
  rw [show (r:ℝ)/C = a from rfl, he]
  calc
    a * (a * (a * Real.sqrt (Real.sqrt (Real.sqrt a)))) ≤
        a * (a * (a * ((v:ℝ)/C))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv ha) ha) ha
    _ ≤ a * (a * ((ceilDiv (r*v) C:ℝ)/C)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_scale r v hC) ha) ha
    _ ≤ a * ((ceilDiv (r*ceilDiv (r*v) C) C:ℝ)/C) :=
      mul_le_mul_of_nonneg_left (mul_scale r _ hC) ha
    _ ≤ (upper25_8 C r:ℝ)/C := mul_scale r _ hC

/-- A direct integer comparison also certifies a proposed upper bound for the fractional power. -/
theorem pow25_8_le_of_int {C r v : ℕ} (hC : 0 < C) (h : r^25 ≤ v^8*C^17) :
    ((r:ℝ)/C) ^ (25/8:ℝ) ≤ (v:ℝ)/C := by
  have hC' : (0:ℝ) < C := by exact_mod_cast hC
  have hh : (r:ℝ)^25 ≤ (v:ℝ)^8 * (C:ℝ)^17 := by exact_mod_cast h
  have hq : ((r:ℝ)/C)^25 ≤ ((v:ℝ)/C)^8 := by
    rw [div_pow, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    rw [show (C:ℝ)^25 = (C:ℝ)^17*(C:ℝ)^8 by ring, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hh (by positivity)
  apply (Real.rpow_le_rpow_iff (by positivity) (by positivity) (by norm_num : (0:ℝ)<8)).mp
  rw [← Real.rpow_mul (by positivity), show (25/8:ℝ)*8 = ((25:ℕ):ℝ) by norm_num,
    Real.rpow_natCast, show (8:ℝ) = ((8:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  exact hq


end Favard.DualPower17
