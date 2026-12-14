import Mathlib.Data.Nat.Sqrt

namespace Favard.DualPower17

/-- The integer square-root checks used to generate an ordinate imply it is the floor. -/
theorem floorSqrt_eq {n t : ℕ} (h₀ : t ^ 2 ≤ n) (h₁ : n < (t+1) ^ 2) :
    t = n.sqrt := Nat.eq_sqrt'.2 ⟨h₀, h₁⟩

/-- Division with upward rounding. -/
def ceilDiv (n d : ℕ) : ℕ := (n+d-1)/d

theorem le_mul_ceilDiv (n : ℕ) {d : ℕ} (hd : 0 < d) : n ≤ d * ceilDiv n d := by
  rw [ceilDiv]
  have h := Nat.mod_add_div (n+d-1) d
  have h' := Nat.mod_lt (n+d-1) hd
  omega

theorem ceilDiv_le {n d u : ℕ} (hd : 0 < d) (h : n ≤ d*u) : ceilDiv n d ≤ u := by
  rw [ceilDiv, ← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hd, Nat.succ_mul, Nat.mul_comm u d]
  omega

/-- Normalization of a positive integer vector by an upper bound on its maximum. -/
theorem upward_normalization {x top cap : ℕ} (hx : 0 < x) (ht : x ≤ top) (hc : 0 < cap) :
    0 < ceilDiv x (ceilDiv top cap) ∧ ceilDiv x (ceilDiv top cap) ≤ cap := by
  have hu : 0 < ceilDiv top cap := by
    apply Nat.pos_of_ne_zero
    intro hzero
    have hh := le_mul_ceilDiv top hc
    rw [hzero, Nat.mul_zero] at hh
    omega
  constructor
  · apply Nat.pos_of_ne_zero
    intro hzero
    have hh := le_mul_ceilDiv x hu
    rw [hzero, Nat.mul_zero] at hh
    omega
  · apply ceilDiv_le hu
    exact Nat.le_trans ht (by simpa [Nat.mul_comm] using le_mul_ceilDiv top hc)

/-- Integer rounding upward after scaling by a square root. -/
def sqrtUp (n : ℕ) : ℕ :=
  if n = 0 then 0 else (n-1).sqrt+1

theorem sqrtUp_le_sq (n : ℕ) : n ≤ (sqrtUp n)^2 := by
  by_cases h : n = 0
  · simp [h, sqrtUp]
  · rw [sqrtUp, ite_eq_right h]
    have hh := Nat.succ_le_succ_sqrt' (n-1)
    omega

theorem sqrtUp_min (n : ℕ) {t : ℕ} (h : n ≤ t^2) : sqrtUp n ≤ t := by
  by_cases h₀ : n = 0
  · simp [h₀, sqrtUp]
  · rw [sqrtUp, ite_eq_right h₀]
    exact Nat.succ_le_of_lt (Nat.sqrt_lt'.2 (by omega))

/-- The two strict and weak comparisons certify the upward root used by the verifier. -/
theorem sqrtUp_eq_of_checks {n t : ℕ} (hn : 0 < n)
    (h₀ : (t-1)^2 < n) (h₁ : n ≤ t^2) : sqrtUp n = t := by
  have ht : 1 ≤ t := by
    by_contra h
    have hz : t = 0 := by omega
    simp [hz] at h₁
    omega
  have hleft : (t-1)^2 ≤ n-1 := by omega
  have hright : n-1 < ((t-1)+1)^2 := by
    rw [Nat.sub_add_cancel ht]
    omega
  have he := floorSqrt_eq hleft hright
  rw [sqrtUp, ite_eq_right (show n ≠ 0 by omega), ← he, Nat.sub_add_cancel ht]

/-- Three upward square roots followed by three upward products at scale C. -/
def upper25_8 (C r : ℕ) : ℕ :=
  let s := sqrtUp (C * r)
  let t := sqrtUp (C * s)
  let v := sqrtUp (C * t)
  ceilDiv (r * ceilDiv (r * ceilDiv (r * v) C) C) C

/-- Normalization in the spline generator using a positive maximum. -/
theorem downward_normalization {x top cap : ℕ} (hx : x ≤ top) (ht : 0 < top) :
    cap*x/top ≤ cap := by
  rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul ht]
  calc
    cap*x ≤ cap*top := Nat.mul_le_mul_left _ hx
    _ < (cap+1)*top := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) ht


end Favard.DualPower17
