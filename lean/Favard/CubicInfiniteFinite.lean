import Favard.CubicSpectrum
import Favard.TripleGeometry

/-! The finite binary digit measures realize the cosine polynomials. -/
noncomputable section
open Finset
namespace Favard

theorem fourierAtom_div_left (x s d : ℝ) :
    fourierAtom (x/d) s = fourierAtom x (s/d) := by
  unfold fourierAtom phaseRate
  congr 1
  push_cast
  ring

theorem fourierAtom_mul_left (x s d : ℝ) :
    fourierAtom (d*x) s = fourierAtom x (d*s) := by
  unfold fourierAtom phaseRate
  congr 1
  push_cast
  ring

theorem norm_fourierAtom_half_sum (x s : ℝ) :
    ‖((1 + fourierAtom x s)/2 : ℂ)‖ = |Real.cos (Real.pi*x*s)| := by
  let u := Real.pi*x*s
  have he : fourierAtom x s = Complex.exp ((-2*(u:ℂ))*Complex.I) := by
    unfold fourierAtom phaseRate u
    congr 1
    push_cast
    ring
  have hfactor : (1 + fourierAtom x s)/2 =
      Complex.exp (-(u:ℂ)*Complex.I) * (Real.cos u : ℂ) := by
    rw [he, Complex.ofReal_cos, Complex.cos, ← mul_div_assoc, mul_add,
      ← Complex.exp_add, ← Complex.exp_add]
    rw [show -(u:ℂ)*Complex.I + (u:ℂ)*Complex.I = 0 by ring, Complex.exp_zero,
      show -(u:ℂ)*Complex.I + -(u:ℂ)*Complex.I = (-2*(u:ℂ))*Complex.I by ring]
  rw [hfactor, norm_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I,
    Complex.norm_real, Real.norm_eq_abs, one_mul]

theorem cubicCoord_head (b : ℕ) (s : ℝ) :
    cubicCoord (b+1) s = |Real.cos (3*Real.pi*(s/4))| * cubicCoord b (s/4) := by
  induction b with
  | zero => simp [cubicCoord]
  | succ b ih =>
    rw [cubicCoord, ih, cubicCoord]
    rw [show s/(4:ℝ)^(b+1+1) = (s/4)/(4:ℝ)^(b+1) by rw [pow_succ']; ring]
    ring

namespace TripleGeometry

private def bitsCons (b : ℕ) : Bit × Bits b ≃ Bits (b+1) where
  toFun a := List.Vector.cons a.1 a.2
  invFun w := (w.head, w.tail)
  left_inv a := by simp [List.Vector.head_cons, List.Vector.tail_cons]
  right_inv := List.Vector.cons_head_tail

/-- The Fourier transform of the uniform binary geometric prefix. -/
def bitFourier (b : ℕ) (s : ℝ) : ℂ :=
  (2:ℂ)⁻¹^b * ∑ w : Bits b, fourierAtom (bitValue w.val) s

private theorem bitFourier_succ (b : ℕ) (s : ℝ) :
    bitFourier (b+1) s = ((1+fourierAtom (3/4) s)/2) * bitFourier b (s/4) := by
  have hsplit (a : Bit) (w : Bits b) :
      fourierAtom (bitValue (bitsCons b (a,w)).val) s =
        fourierAtom ((3*(a.val:ℝ))/4) s * fourierAtom (bitValue w.val) (s/4) := by
    change fourierAtom ((3*(a.val:ℝ)+bitValue w.val)/4) s = _
    rw [add_div, fourierAtom_add, fourierAtom_div_left (bitValue w.val)]
  unfold bitFourier
  rw [← (bitsCons b).sum_comp, Fintype.sum_prod_type]
  simp_rw [hsplit, ← mul_sum, ← sum_mul]
  rw [Fin.sum_univ_two]
  norm_num [fourierAtom, phaseRate, pow_succ]
  ring

theorem norm_bitFourier (b : ℕ) (s : ℝ) : ‖bitFourier b s‖ = cubicCoord b s := by
  induction b generalizing s with
  | zero =>
    have h (w : Bits 0) : w.val = [] := List.length_eq_zero_iff.mp w.property
    simp [bitFourier, h, bitValue, fourierAtom, phaseRate, card_vector, cubicCoord]
  | succ b ih =>
    rw [bitFourier_succ, norm_mul, norm_fourierAtom_half_sum, ih, cubicCoord_head]
    congr 3
    ring

/-- The reflected second coordinate has the same Fourier modulus after taking the product. -/
theorem norm_pair_bitFourier (b : ℕ) (z s : ℝ) :
    ‖(4:ℂ)⁻¹^b * ∑ p : Bits b × Bits b,
      fourierAtom ((1-z)*bitValue p.1.val - z*bitValue p.2.val) s‖ = cubicProjection b z s := by
  have hsplit (p : Bits b × Bits b) :
      fourierAtom ((1-z)*bitValue p.1.val - z*bitValue p.2.val) s =
        fourierAtom (bitValue p.1.val) ((1-z)*s) *
          fourierAtom (bitValue p.2.val) (-(z*s)) := by
    rw [sub_eq_add_neg, ← neg_mul, fourierAtom_add, fourierAtom_mul_left,
      fourierAtom_mul_left, neg_mul]
  simp_rw [hsplit]
  rw [Fintype.sum_prod_type]
  simp only [← mul_sum, ← sum_mul]
  have h : (4:ℂ)⁻¹^b = (2:ℂ)⁻¹^b * (2:ℂ)⁻¹^b := by
    rw [← mul_pow]
    norm_num
  rw [h, mul_mul_mul_comm]
  change ‖bitFourier b ((1-z)*s) * bitFourier b (-(z*s))‖ = _
  rw [norm_mul, norm_bitFourier, norm_bitFourier, cubicCoord_neg]
  rfl

end TripleGeometry
end Favard
