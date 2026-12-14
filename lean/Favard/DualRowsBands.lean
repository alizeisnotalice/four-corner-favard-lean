import Favard.DualRowsData
import Mathlib.Tactic.Ring

/-! Aggregate equal digit differences before finite checking. -/
namespace Favard.DualRows

def sumBands (r : Template) (f : ℤ → ℤ → ℕ) : ℕ :=
  let a : ℤ := r.A
  let b : ℤ := r.B
  let c : ℤ := 3 * (r.R : ℤ)
  4*f 0 0 + 2*f a b + 2*f (-b) (-a) + 2*f (c-b) (c-a) + 2*f (a-c) (b-c) +
    f c c + f (-c) (-c) + f (c-2*b) (c-2*a) + f (2*a-c) (2*b-c)

theorem sumBands_eq (r : Template) (f : ℤ → ℤ → ℕ) (hab : r.A ≤ r.B) :
    sumBands r f = sum16 (fun d => f (lo r d) (hi r d)) := by
  have h : (r.A:ℤ) ≤ r.B := by exact_mod_cast hab
  simp only [sumBands, sum16, lo, hi, delta, digit]
  have htwo : ((2 : Fin 4) : ℕ) = 2 := rfl
  norm_num only [htwo, Fin.val_zero, Fin.val_one, Fin.val_ofNat, sub_zero, sub_self, zero_sub]
  have he₁ (t : ℤ) : t-(3*(r.R:ℤ)-t) = 2*t-3*r.R := by ring
  have he₂ (t : ℤ) : 3*(r.R:ℤ)-t-t = 3*r.R-2*t := by ring
  have he₃ (t : ℤ) : 3*(r.R:ℤ)-(3*r.R-t) = t := by ring
  have he₄ (t : ℤ) : 3*(r.R:ℤ)-t-3*r.R = -t := by ring
  have he₅ (t : ℤ) : -(3*(r.R:ℤ)-t) = t-3*r.R := by ring
  simp only [he₁,he₂,he₃,he₄,he₅,min_self,max_self]
  have h₁ : -(r.B:ℤ) ≤ -(r.A:ℤ) := by omega
  have h₂ : 3*(r.R:ℤ)-r.B ≤ 3*r.R-r.A := by omega
  have h₃ : (r.A:ℤ)-3*r.R ≤ (r.B:ℤ)-3*r.R := by omega
  have h₄ : 3*(r.R:ℤ)-2*r.B ≤ 3*r.R-2*r.A := by omega
  have h₅ : 2*(r.A:ℤ)-3*r.R ≤ 2*(r.B:ℤ)-3*r.R := by omega
  simp only [min_eq_left h, max_eq_right h, min_eq_right h₁, max_eq_left h₁,
    min_eq_right h₂, max_eq_left h₂, min_eq_left h₃, max_eq_right h₃,
    min_eq_right h₄, max_eq_left h₄, min_eq_left h₅, max_eq_right h₅]
  ring

def fastDen (r : Template) (e : ℤ) : ℕ :=
  sumBands r (fun lo hi => minAt (knot r) (e+lo) (hi-lo).toNat)
def fastMajorant (r : Template) (i : ℤ) : ℕ :=
  sumBands r (fun lo hi => maxAt (fun e => cellWeight r (e/4) * ratio r e^3) (i-hi) (hi-lo).toNat)

theorem fastDen_correct (r : Template) (e : ℤ) (hab : r.A ≤ r.B) :
    fastDen r e = sum16 (lower r e) := sumBands_eq r _ hab

theorem fastMajorant_correct (r : Template) (i : ℤ) (hab : r.A ≤ r.B) :
    fastMajorant r i = sum16 (upper r i) := sumBands_eq r _ hab

end Favard.DualRows
