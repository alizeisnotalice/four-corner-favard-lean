import Favard.BalancedEndpointInverseData
import Mathlib.Tactic.Ring

/-! Aggregate equal digit differences before finite checking. -/
namespace Favard.BalancedEndpointInverse

def sumBands (r : Template) (f : ℤ → ℤ → ℕ) : ℕ :=
  let a : ℤ := r.A
  let b : ℤ := r.B
  let c : ℤ := 3 * (r.R : ℤ)
  4*f 0 0 + 2*f a b + 2*f (-b) (-a) + 2*f (c-b) (c-a) + 2*f (a-c) (b-c) +
    f c c + f (-c) (-c) + f (c-2*b) (c-2*a) + f (2*a-c) (2*b-c)

theorem sumBands_eq (r : Template) (f : ℤ → ℤ → ℕ) (hab : r.A ≤ r.B) :
    sumBands r f = sum16 (fun d => f (lo r d) (hi r d)) := by
  have h : (r.A:ℤ) ≤ r.B := by exact_mod_cast hab
  have hd₀ (U : ℕ) : digit r U 0 = 0 := rfl
  have hd₁ (U : ℕ) : digit r U 1 = U := rfl
  have hd₂ (U : ℕ) : digit r U 2 = 3*(r.R:ℤ)-U := rfl
  have hd₃ (U : ℕ) : digit r U 3 = 3*(r.R:ℤ) := rfl
  simp only [sumBands, sum16, lo, hi, delta, hd₀, hd₁, hd₂, hd₃, sub_zero, sub_self, zero_sub]
  have he₁ (t : ℤ) : t-(3*(r.R:ℤ)-t) = 2*t-3*r.R := by ring
  have he₂ (t : ℤ) : 3*(r.R:ℤ)-t-t = 3*r.R-2*t := by ring
  have he₃ (t : ℤ) : 3*(r.R:ℤ)-(3*r.R-t) = t := by ring
  have he₄ (t : ℤ) : 3*(r.R:ℤ)-t-3*r.R = -t := by ring
  have he₅ (t : ℤ) : -(3*(r.R:ℤ)-t) = t-3*r.R := by ring
  rw [he₁, he₁, he₂, he₂, he₃, he₃, he₄, he₄,he₅,he₅]
  repeat' first | rw [min_self] | rw [max_self] |
    rw [min_eq_left (by omega)] | rw [min_eq_right (by omega)] |
    rw [max_eq_left (by omega)] | rw [max_eq_right (by omega)]
  ring

def fastDen (r : Template) (e : ℤ) : ℕ :=
  sumBands r (fun lo hi => minAt (knot r) (e+lo) (hi-lo).toNat)
def fastMajorant (r : Template) (i : ℤ) : ℕ :=
  sumBands r (fun lo hi => maxAt (fun e => cellWeight r (e/4) * ratio r e^6) (i-hi) (hi-lo).toNat)

theorem fastDen_correct (r : Template) (e : ℤ) (hab : r.A ≤ r.B) :
    fastDen r e = sum16 (lower r e) :=
  sumBands_eq r (fun lo hi => minAt (knot r) (e+lo) (hi-lo).toNat) hab

theorem fastMajorant_correct (r : Template) (i : ℤ) (hab : r.A ≤ r.B) :
    fastMajorant r i = sum16 (upper r i) :=
  sumBands_eq r (fun lo hi => maxAt (fun e => cellWeight r (e/4)*ratio r e^6) (i-hi) (hi-lo).toNat) hab

end Favard.BalancedEndpointInverse
