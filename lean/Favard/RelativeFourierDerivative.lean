import Favard.RelativeFourierMultiplier

/-! Pointwise bounds for differentiating the actual frozen symbol in angle. -/
noncomputable section
open Set
namespace Favard

def relativeSymbolDiff (k : ℕ) (s z : ℝ) := frozenSymbol (k+1) z s - frozenSymbol k z s

def relativeSymbolEnergy (e : Bool) (k : ℕ) (z s : ℝ) : ℝ :=
  if e then ‖deriv (relativeSymbolDiff k s) z‖^2 else ‖relativeSymbolDiff k s z‖^2

def relativeProductMajorant (k : ℕ) (z s : ℝ) : ℝ :=
  relativeDigitFactor false k ((1-z)*s)*relativeDigitFactor false k (z*s) +
  relativeDigitFactor true k ((1-z)*s)*relativeDigitFactor false k (z*s) +
  relativeDigitFactor false k ((1-z)*s)*relativeDigitFactor true k (z*s)

theorem relativeProductMajorant_nonneg (k : ℕ) (z s : ℝ) : 0 ≤ relativeProductMajorant k z s := by
  unfold relativeProductMajorant
  exact add_nonneg (add_nonneg
    (mul_nonneg (relativeDigitFactor_nonneg _ _ _) (relativeDigitFactor_nonneg _ _ _))
    (mul_nonneg (relativeDigitFactor_nonneg _ _ _) (relativeDigitFactor_nonneg _ _ _)))
    (mul_nonneg (relativeDigitFactor_nonneg _ _ _) (relativeDigitFactor_nonneg _ _ _))

private theorem derivative_three_terms {a b c : ℂ} {x y z K : ℝ}
    (ha : ‖a‖ ≤ K*x) (hb : ‖b‖ ≤ K*y) (hc : ‖c‖ ≤ K*z) :
    ‖a+(b+c)‖^2 ≤ 3*K^2*(x^2+y^2+z^2) := by
  have hl := (norm_add_le a (b+c)).trans (add_le_add le_rfl (norm_add_le b c))
  have h := pow_le_pow_left₀ (norm_nonneg _) (hl.trans (add_le_add ha (add_le_add hb hc))) 2
  have hdiff : 0 ≤ K^2*((x-y)^2+(y-z)^2+(z-x)^2) :=
    mul_nonneg (sq_nonneg _) (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _))
  linarith only [h,hdiff]

private theorem digitPair_derivative (k : ℕ) (s z : ℝ) :
    let f := digitFourier k
    let x := (1-z)*s
    let y := z*s
    HasDerivAt (fun u => f ((1-u)*s) * f (u*s))
      (((-s) • deriv f x)*f y + f x * (s • deriv f y)) z := by
  let f := digitFourier k
  have hd (x : ℝ) : HasDerivAt f (deriv f x) x := (digitFourier_hasDerivAt k x).differentiableAt.hasDerivAt
  have da := (hd ((1-z)*s)).scomp z (((hasDerivAt_id z).const_sub 1).mul_const s)
  have db := (hd (z*s)).scomp z ((hasDerivAt_id z).mul_const s)
  simpa only [neg_one_mul,one_mul,Function.comp_apply,id_eq] using da.fun_mul db

/-- The zeroth and first angular derivatives have the same squared
frequency cutoff, with the first derivative costing max(1,|s|)^2. -/
theorem relativeSymbolEnergy_pointwise (e : Bool) (k : ℕ) {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) (s : ℝ) :
    relativeSymbolEnergy e k z s ≤ 3*(100*Real.pi^2)^2 *
      (if e then max 1 |s| ^ 2 else 1) *
      min ((|s|/(4:ℝ)^k)^4) (((4:ℝ)^k/|s|)^4) * relativeProductMajorant k z s := by
  let f := digitFourier k
  let x := (1-z)*s
  let y := z*s
  let D := relativeMultiplier k z s
  let S := min ((|s|/(4:ℝ)^k)^2) (((4:ℝ)^k/|s|)^2)
  let C := 100*Real.pi^2
  let K := C*max 1 |s| *S
  have hS : 0 ≤ S := le_min (sq_nonneg _) (sq_nonneg _)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have heq : S^2 = min ((|s|/(4:ℝ)^k)^4) (((4:ℝ)^k/|s|)^4) := by
    dsimp only [S]
    rw [min_pow_of_nonneg (sq_nonneg _) (sq_nonneg _)]
    simp only [← pow_mul]
  have hD : |D| ≤ C*S := relativeMultiplier_bound k hz s
  have hF (u : ℝ) := frozen_increment_factor k u s
  have hM : 0 ≤ relativeProductMajorant k z s := relativeProductMajorant_nonneg _ _ _
  have hmono : (‖f x‖*‖f y‖)^2 ≤ relativeProductMajorant k z s := by
    unfold relativeProductMajorant relativeDigitFactor
    simp only [Bool.false_eq_true, ↓reduceIte,mul_pow]
    linarith only [mul_nonneg (sq_nonneg ‖deriv f x‖) (sq_nonneg ‖f y‖),
      mul_nonneg (sq_nonneg ‖f x‖) (sq_nonneg ‖deriv f y‖)]
  cases e
  · change ‖frozenSymbol (k+1) z s-frozenSymbol k z s‖^2 ≤ _
    rw [hF, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
    have ht := mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hD 2) hmono (sq_nonneg _) (sq_nonneg _)
    change |D|^2 * (‖f x‖*‖f y‖)^2 ≤ 3*C^2*1*_ * relativeProductMajorant k z s
    rw [← heq]
    linarith only [ht, mul_nonneg (sq_nonneg (C*S)) hM]
  · obtain ⟨d,hd,hder⟩ := relativeMultiplier_derivative k hz s
    have hDS : |D| *|s| ≤ K := by
      have h := mul_le_mul hD (le_max_right 1 |s|) (abs_nonneg _) (mul_nonneg hC hS)
      dsimp [K]
      linarith only [h]
    have hp := digitPair_derivative k s z
    have hder' := hd.ofReal_comp.fun_mul hp
    have he : relativeSymbolDiff k s = fun u => (relativeMultiplier k u s : ℂ) *
        (f ((1-u)*s)*f (u*s)) := funext hF
    change ‖deriv (relativeSymbolDiff k s) z‖^2 ≤ _
    rw [he,hder'.deriv,mul_add]
    have h₁ : ‖(d:ℂ)*(f x*f y)‖ ≤ K*(‖f x‖*‖f y‖) := by
      rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right hder (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    have h₂ : ‖(D:ℂ)*(((-s) • deriv f x)*f y)‖ ≤ K*(‖deriv f x‖*‖f y‖) := by
      rw [norm_mul,norm_mul,norm_smul,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_neg]
      linarith only [mul_le_mul_of_nonneg_right hDS (mul_nonneg (norm_nonneg (deriv f x)) (norm_nonneg (f y)))]
    have h₃ : ‖(D:ℂ)*(f x*(s • deriv f y))‖ ≤ K*(‖f x‖*‖deriv f y‖) := by
      rw [norm_mul,norm_mul,norm_smul,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
      linarith only [mul_le_mul_of_nonneg_right hDS (mul_nonneg (norm_nonneg (f x)) (norm_nonneg (deriv f y)))]
    refine (derivative_three_terms h₁ h₂ h₃).trans_eq ?_
    change 3*(C*max 1 |s| *S)^2 * _ = 3*C^2*(max 1 |s|)^2*_ * _
    rw [← heq]
    unfold relativeProductMajorant relativeDigitFactor
    simp only [Bool.false_eq_true, ↓reduceIte,mul_pow]
    dsimp only [x,y,f]
    ring

private def angularDigitPairDeriv (k : ℕ) (z s : ℝ) : ℂ :=
  ((-s) • deriv (digitFourier k) ((1-z)*s))*digitFourier k (z*s) +
    digitFourier k ((1-z)*s)*(s • deriv (digitFourier k) (z*s))

private theorem symbol_factor (k : ℕ) (s z : ℝ) :
    frozenSymbol k z s = (relativeTentFactor k s : ℂ) *
      (digitFourier k ((1-z)*s)*digitFourier k (z*s)) := by
  unfold frozenSymbol relativeTentFactor
  rw [fourier_scaledTent (by positivity), neg_mul, digitFourier_neg]
  push_cast
  rfl

private theorem symbol_angle_derivative (k : ℕ) (s z : ℝ) :
    HasDerivAt (fun w => frozenSymbol k w s)
      ((relativeTentFactor k s : ℂ)*angularDigitPairDeriv k z s) z := by
  simp_rw [symbol_factor k s]
  exact (digitPair_derivative k s z).const_mul _

theorem relativeSymbolEnergy_continuous (e : Bool) (k : ℕ) :
    Continuous (relativeSymbolEnergy e k).uncurry := by
  have hf (n : ℕ) := continuous_digitFourier n
  have hd (n : ℕ) := continuous_deriv_digitFourier n
  have ht (n : ℕ) : Continuous (relativeTentFactor n) := by
    unfold relativeTentFactor
    fun_prop
  have hí (n : ℕ) : Continuous (angularDigitPairDeriv n).uncurry := by
    unfold angularDigitPairDeriv Function.uncurry
    fun_prop
  cases e
  · change Continuous (fun p : ℝ × ℝ => ‖frozenSymbol (k+1) p.1 p.2-frozenSymbol k p.1 p.2‖^2)
    simp_rw [symbol_factor]
    fun_prop
  · have he (z s : ℝ) := ((symbol_angle_derivative (k+1) s z).sub
        (symbol_angle_derivative k s z)).deriv
    change Continuous (fun p : ℝ × ℝ => ‖deriv (fun w => frozenSymbol (k+1) w p.2 -
      frozenSymbol k w p.2) p.1‖^2)
    have he' (z s : ℝ) : deriv (fun w => frozenSymbol (k+1) w s - frozenSymbol k w s) z =
        (relativeTentFactor (k+1) s : ℂ)*angularDigitPairDeriv (k+1) z s -
        (relativeTentFactor k s : ℂ)*angularDigitPairDeriv k z s := he z s
    simp_rw [he']
    change Continuous (fun p : ℝ × ℝ => ‖(relativeTentFactor (k+1) p.2 : ℂ)*
       (angularDigitPairDeriv (k+1)).uncurry p - (relativeTentFactor k p.2 : ℂ)*
       (angularDigitPairDeriv k).uncurry p‖^2)
    fun_prop

theorem relativeSymbolEnergy_even (e : Bool) (k : ℕ) (z s : ℝ) :
    relativeSymbolEnergy e k z (-s) = relativeSymbolEnergy e k z s := by
  have he (n : ℕ) (w : ℝ) : frozenSymbol n w (-s) = frozenSymbol n w s := by
    rw [symbol_factor,symbol_factor]
    unfold relativeTentFactor
    simp only [neg_div,mul_neg,Real.sinc_neg,digitFourier_neg]
  have h : relativeSymbolDiff k (-s) = relativeSymbolDiff k s :=
    funext fun w => by simp only [relativeSymbolDiff,he]
  simp only [relativeSymbolEnergy,h]

end Favard
