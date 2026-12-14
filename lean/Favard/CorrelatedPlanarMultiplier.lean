import Favard.CorrelatedPlanarProjected
import Favard.CorrelatedPlanarBands

/-! Scale bounds for a projected triangular Fourier increment. The low-frequency
linear estimate already suffices for summing the bands at the collision rate. -/
noncomputable section
open Set Finset
open scoped FourierTransform
namespace Favard.CorrelatedPlanar

set_option maxHeartbeats 1200000

theorem invScale_eq (n : ℕ) : invScale n = ((4:ℝ)^n)⁻¹ := by
  simp [invScale, inv_pow]

theorem invScale_pos (n : ℕ) : 0 < invScale n := by rw [invScale_eq]; positivity

theorem norm_tentSymbol_le_one (n : ℕ) (s : ℝ) : ‖tentSymbol n s‖ ≤ 1 := by
  simpa only [fourier_scaledTent (by positivity : 0 < (4:ℝ)^n), tentSymbol] using
    norm_fourier_scaledTent_le_one (T := (4:ℝ)^n) (by positivity) s

private theorem norm_tentSymbol_tail (n : ℕ) {s : ℝ} (hs : s ≠ 0) :
    ‖tentSymbol n s‖ ≤ (|invScale n*s|)⁻¹ ^ 2 := by
  have h := norm_fourier_scaledTent_le (T := (4:ℝ)^n) (by positivity) hs
  rw [fourier_scaledTent (by positivity), ← tentSymbol] at h
  refine ((h.trans (min_le_right _ _))).trans ?_
  refine pow_le_pow_left₀ (by positivity) ?_ _
  rw [abs_mul, abs_of_pos (invScale_pos n), invScale_eq, mul_inv_rev, inv_inv, ← div_eq_inv_mul]
  apply div_le_div_of_nonneg_left (by positivity) (abs_pos.mpr hs)
  exact le_mul_of_one_le_left (abs_nonneg s) (by linarith [Real.two_le_pi])

private theorem tentSymbol_sub_one_linear (n : ℕ) (s : ℝ) :
    ‖tentSymbol n s-1‖ ≤ Real.pi^2*|invScale n*s| := by
  have h2 : ‖tentSymbol n s-1‖ ≤ Real.pi^2*(invScale n*s)^2 := by
    rw [norm_sub_rev, tentSymbol, ← fourier_scaledTent (T := (4:ℝ)^n) (by positivity)]
    simpa [invScale_eq, div_eq_mul_inv, mul_comm s] using
      norm_one_sub_fourier_scaledTent_le (T := (4:ℝ)^n) (by positivity) s
  by_cases h : |invScale n*s| ≤ 1
  · refine h2.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
    rw [← sq_abs]
    nlinarith only [mul_le_mul_of_nonneg_left h (abs_nonneg (invScale n*s))]
  · refine (norm_sub_le _ _).trans ?_
    rw [norm_one]
    have hh := norm_tentSymbol_le_one n s
    have hp := mul_le_mul_of_nonneg_left (le_of_not_ge h) (sq_nonneg Real.pi)
    nlinarith only [hh,hp,Real.two_le_pi,sq_nonneg (Real.pi-2)]

private theorem weight_le_freq (n : ℕ) (s : ℝ) :
    |invScale n*s| ≤ max 1 |s| := by
  rw [abs_mul, abs_of_pos (invScale_pos n)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (invScale_le_one n)).trans (le_max_right _ _)

private theorem tentSymbol_tail_succ (n : ℕ) {s : ℝ} (hs : s ≠ 0) :
    ‖tentSymbol (n+1) s‖ ≤ 16*(|invScale n*s|)⁻¹ ^ 2 := by
  refine (norm_tentSymbol_tail (n+1) hs).trans_eq ?_
  rw [invScale_succ, show invScale n/4*s = (invScale n*s)/4 by ring, abs_div,
    abs_of_pos (by norm_num : (0:ℝ)<4), inv_div, div_eq_mul_inv, mul_pow]
  norm_num

def gainConstant : ℝ := 100*Real.pi^2

theorem gainConstant_pos : 0 < gainConstant := by unfold gainConstant; positivity

theorem multiplier_low {p : Law} (hp : Probability p) (n : ℕ)
    {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) (s : ℝ) :
    ‖multiplier p n z s‖ ≤ gainConstant*|invScale n*s| := by
  let A := letterProjection (p n) z (invScale n*s)
  let X := tentSymbol n s
  let Y := tentSymbol (n+1) s
  change ‖Y*A-X‖ ≤ _
  rw [show Y*A-X = (Y*(A-1)+(Y-1))-(X-1) by ring]
  refine (norm_sub_le _ _).trans ?_
  have hY : ‖Y‖ ≤ 1 := norm_tentSymbol_le_one _ _
  have hA : ‖A-1‖ ≤ 2*Real.pi*|invScale n*s| :=
    letterProjection_sub_one_le (hp.1 n) (hp.2 n) hz _
  have hX := tentSymbol_sub_one_linear n s
  have hY' := tentSymbol_sub_one_linear (n+1) s
  have hY'' : Real.pi^2*|invScale (n+1)*s| ≤ Real.pi^2*|invScale n*s| := by
    rw [invScale_succ, show invScale n/4*s = (invScale n*s)/4 by ring, abs_div,
      abs_of_pos (by norm_num : (0:ℝ)<4)]
    exact mul_le_mul_of_nonneg_left (div_le_self (abs_nonneg _) (by norm_num)) (sq_nonneg _)
  have hA' := mul_le_mul_of_nonneg_right hY (norm_nonneg (A-1))
  rw [one_mul] at hA'
  have hcompare := mul_le_mul_of_nonneg_right
    (show 2*Real.pi+2*Real.pi^2 ≤ gainConstant by
      have hh := mul_le_mul_of_nonneg_left Real.two_le_pi Real.pi_pos.le
      unfold gainConstant
      nlinarith only [hh,sq_nonneg Real.pi]) (abs_nonneg (invScale n*s))
  have htriangle := norm_add_le (Y*(A-1)) (Y-1)
  rw [norm_mul] at htriangle
  change ‖Y*(A-1)+(Y-1)‖ + ‖X-1‖ ≤ _
  change ‖X-1‖ ≤ _ at hX
  change ‖Y-1‖ ≤ _ at hY'
  linarith only [htriangle,hA',hA,hX,hY',hY'',hcompare]

theorem multiplier_high {p : Law} (hp : Probability p) (n : ℕ) (z : ℝ)
    {s : ℝ} (hs : s ≠ 0) :
    ‖multiplier p n z s‖ ≤ gainConstant*(|invScale n*s|)⁻¹ ^ 2 := by
  unfold multiplier
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul]
  have hA := norm_letter_le (hp.1 n) (hp.2 n) (z*(invScale n*s)) ((1-z)*(invScale n*s))
  change ‖letterProjection (p n) z (invScale n*s)‖ ≤ 1 at hA
  have hy := mul_le_of_le_one_right (norm_nonneg (tentSymbol (n+1) s)) hA
  have hconst := mul_le_mul_of_nonneg_right (show (17:ℝ) ≤ gainConstant by
    unfold gainConstant
    have hp := mul_le_mul_of_nonneg_left Real.two_le_pi Real.pi_pos.le
    nlinarith only [hp,Real.two_le_pi]) (sq_nonneg (|invScale n*s|)⁻¹)
  linarith only [hy, norm_tentSymbol_tail n hs, tentSymbol_tail_succ n hs,hconst]

theorem multiplierGrad_low {p : Law} (hp : Probability p) (n : ℕ) (z s : ℝ) :
    ‖multiplierGrad p n z s‖ ≤ gainConstant*max 1 |s| * |invScale n*s| := by
  unfold multiplierGrad
  rw [norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (norm_tentSymbol_le_one _ _)).trans ?_
  refine (norm_letterAngleGrad_le (hp.1 n) (hp.2 n) _ _).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  have h : 4*Real.pi ≤ gainConstant := by
    have hh := mul_le_mul_of_nonneg_left Real.two_le_pi Real.pi_pos.le
    unfold gainConstant
    nlinarith only [hh,sq_nonneg Real.pi]
  exact h.trans (le_mul_of_one_le_right gainConstant_pos.le (le_max_left _ _))

theorem multiplierGrad_high {p : Law} (hp : Probability p) (n : ℕ) (z : ℝ)
    {s : ℝ} (hs : s ≠ 0) :
    ‖multiplierGrad p n z s‖ ≤ gainConstant*max 1 |s| * (|invScale n*s|)⁻¹ ^ 2 := by
  unfold multiplierGrad
  rw [norm_mul]
  have hA := norm_letterAngleGrad_le (hp.1 n) (hp.2 n) z (invScale n*s)
  refine (mul_le_mul (tentSymbol_tail_succ n hs) hA (norm_nonneg _) (by positivity)).trans ?_
  have hconst : 16*(4*Real.pi) ≤ gainConstant := by
    have hp := mul_le_mul_of_nonneg_left Real.two_le_pi Real.pi_pos.le
    unfold gainConstant
    nlinarith only [hp,sq_nonneg Real.pi]
  calc
    _ = (16*(4*Real.pi))*|invScale n*s| * (|invScale n*s|)⁻¹ ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul hconst (weight_le_freq n s) (abs_nonneg _) gainConstant_pos.le) (sq_nonneg _)

def frequencyEnergy (e : Bool) (p : Law) (n : ℕ) (z s : ℝ) : ℝ :=
  if e then ‖projectedGrad p n z s‖^2 else ‖projectedDiff p n z s‖^2

def freqOrder (e : Bool) : ℕ := if e then 2 else 0

theorem frequencyEnergy_nonneg (e : Bool) (p : Law) (n : ℕ) (z s : ℝ) :
    0 ≤ frequencyEnergy e p n z s := by cases e <;> exact sq_nonneg _

theorem frequencyEnergy_le {p : Law} {n : ℕ} {z s r : ℝ} (hr : 0 ≤ r)
    (hB : ‖multiplier p n z s‖ ≤ gainConstant*r)
    (hD : ‖multiplierGrad p n z s‖ ≤ gainConstant*max 1 |s| *r) (e : Bool) :
    frequencyEnergy e p n z s ≤
      3*gainConstant^2*(max 1 |s|)^freqOrder e*r^2*jetEnergy p n (z*s) ((1-z)*s) := by
  let A := ‖projection p n z s‖
  let X := ‖gradient false p n (z*s) ((1-z)*s)‖
  let Y := ‖gradient true p n (z*s) ((1-z)*s)‖
  let W := max 1 |s|
  let K := gainConstant
  have hK := gainConstant_pos.le
  have hW : 0 ≤ W := (abs_nonneg s).trans (le_max_right _ _)
  have hJ : jetEnergy p n (z*s) ((1-z)*s) = A^2+X^2+Y^2 := rfl
  cases e
  · simp only [frequencyEnergy, Bool.false_eq_true, if_false, projectedDiff_eq,
      norm_mul, freqOrder, pow_zero, mul_one, hJ]
    have hb := pow_le_pow_left₀ (norm_nonneg _) hB 2
    change ‖multiplier p n z s‖^2 ≤ (K*r)^2 at hb
    calc
      _ = A^2*‖multiplier p n z s‖^2 := mul_pow _ _ _
      _ ≤ A^2*(K*r)^2 := mul_le_mul_of_nonneg_left hb (sq_nonneg _)
      _ ≤ _ := by
        change A^2*(K*r)^2 ≤ 3*K^2*r^2*(A^2+X^2+Y^2)
        calc
          _ = (K^2*r^2)*A^2 := by ring
          _ ≤ (K^2*r^2)*(3*(A^2+X^2+Y^2)) := mul_le_mul_of_nonneg_left
            (by linarith only [sq_nonneg A,sq_nonneg X,sq_nonneg Y]) (by positivity)
          _ = _ := by ring
  · simp only [frequencyEnergy, if_true, freqOrder, hJ]
    have hg : ‖angleGrad p n z s‖ ≤ W*(X+Y) := by
      unfold angleGrad
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      exact mul_le_mul (le_max_right _ _) (norm_sub_le _ _) (norm_nonneg _) hW
    have hb : ‖projectedGrad p n z s‖ ≤ (K*W*r)*(A+X+Y) := by
      unfold projectedGrad
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul,norm_mul]
      have hx := mul_le_mul hg hB (norm_nonneg _) (mul_nonneg hW (add_nonneg (norm_nonneg _) (norm_nonneg _)))
      have hy := mul_le_mul_of_nonneg_left hD (norm_nonneg (projection p n z s))
      change ‖angleGrad p n z s‖*‖multiplier p n z s‖ ≤ W*(X+Y)*(K*r) at hx
      change A*‖multiplierGrad p n z s‖ ≤ A*(K*W*r) at hy
      change ‖angleGrad p n z s‖*‖multiplier p n z s‖+A*‖multiplierGrad p n z s‖ ≤ _
      linarith only [hx,hy]
    have hsum : (A+X+Y)^2 ≤ 3*(A^2+X^2+Y^2) := by
      nlinarith only [sq_nonneg (A-X),sq_nonneg (A-Y),sq_nonneg (X-Y)]
    calc
      _ ≤ ((K*W*r)*(A+X+Y))^2 := pow_le_pow_left₀ (norm_nonneg _) hb _
      _ = (K*W*r)^2*(A+X+Y)^2 := mul_pow _ _ _
      _ ≤ (K*W*r)^2*(3*(A^2+X^2+Y^2)) := mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
      _ = _ := by change _ = 3*K^2*W^2*r^2*(A^2+X^2+Y^2); ring

end Favard.CorrelatedPlanar
