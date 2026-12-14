import Favard.BalancedHistoryTiltedPhysical
import Favard.RelativeBands

/-! Multiplier and pointwise angular derivative on correlated frequency bands. -/
noncomputable section
open MeasureTheory Set Finset Filter
open scoped FourierTransform
namespace Favard.TiltedPositiveAngular

open CorrelatedPlanar

set_option maxHeartbeats 1000000

def rayX (s U : ℝ) := -(U/3)*s
def rayY (s U : ℝ) := -(1-U/3)*s

private theorem rayX_hasDerivAt (s U : ℝ) : HasDerivAt (rayX s) (-(s/3)) U := by
  have he : rayX s = fun x => (-(s/3))*x := by funext x; unfold rayX; ring
  rw [he]
  simpa only [mul_one,id_eq] using! (hasDerivAt_id U).const_mul (-(s/3))

private theorem rayY_hasDerivAt (s U : ℝ) : HasDerivAt (rayY s) (s/3) U := by
  have he : rayY s = fun x => (s/3)*x-s := by funext x; unfold rayY; ring
  rw [he]
  simpa only [mul_one,id_eq] using! ((hasDerivAt_id U).const_mul (s/3)).sub_const s

private theorem transform_ray_hasDerivAt (p : Law) (n : ℕ) (s U : ℝ) :
    HasDerivAt (fun V => transform p n (rayX s V) (rayY s V))
      ((s/3:ℝ) * (gradient true p n (rayX s U) (rayY s U) -
        gradient false p n (rayX s U) (rayY s U))) U := by
  have hx := rayX_hasDerivAt s U
  have hy := rayY_hasDerivAt s U
  unfold transform gradient Fourier
  simp only [mul_sub,mul_sum,← sum_sub_distrib]
  apply HasDerivAt.fun_sum
  intro w _
  have hf := (fourierAtom_hasDerivAt (center false n w) (rayX s U)).scomp U hx
  have hg := (fourierAtom_hasDerivAt (center true n w) (rayY s U)).scomp U hy
  convert (hf.const_mul (CorrelatedPlanar.wordWeight p n w:ℂ)).fun_mul hg using 1
  all_goals
    try simp only [Complex.real_smul,Function.comp_apply]
    all_goals (push_cast <;> ring)

private theorem letter_ray_hasDerivAt (p : Digit → ℝ) (s U : ℝ) :
    HasDerivAt (fun V => letter p (rayX s V) (rayY s V))
      ((s/3:ℝ) * (letterGradient true p (rayX s U) (rayY s U) -
        letterGradient false p (rayX s U) (rayY s U))) U := by
  have hx := rayX_hasDerivAt s U
  have hy := rayY_hasDerivAt s U
  unfold letter letterGradient
  change HasDerivAt _ (((s/3:ℝ):ℂ) * ((∑ d, (p d : ℂ)*phaseRate (digitPosition true d) *
      fourierAtom (digitPosition false d) (rayX s U) * fourierAtom (digitPosition true d) (rayY s U)) -
        ∑ d, (p d : ℂ)*phaseRate (digitPosition false d) *
      fourierAtom (digitPosition false d) (rayX s U) * fourierAtom (digitPosition true d) (rayY s U))) U
  simp only [mul_sub,mul_sum,← sum_sub_distrib]
  apply HasDerivAt.fun_sum
  intro d _
  have hf := (fourierAtom_hasDerivAt (digitPosition false d) (rayX s U)).scomp U hx
  have hg := (fourierAtom_hasDerivAt (digitPosition true d) (rayY s U)).scomp U hy
  convert (hf.const_mul (p d:ℂ)).fun_mul hg using 1
  all_goals
    try simp only [Complex.real_smul,Function.comp_apply]
    all_goals (push_cast <;> ring)

private def endpointMultiplier (h : ℤ) (n : ℕ) (U s : ℝ) : ℂ :=
  letter (endpointLaw h n) (rayX (invScale n*s) U) (rayY (invScale n*s) U) *
    (relativeTentFactor (n+1) s : ℂ) - relativeTentFactor n s

private theorem endpointSymbolDiff_factor (h : ℤ) (n : ℕ) (U s : ℝ) :
    endpointSymbolDiff h n U s =
      transform (endpointLaw h) n (rayX s U) (rayY s U) * endpointMultiplier h n U s := by
  unfold endpointSymbolDiff endpointSymbol endpointMultiplier
  rw [transform_succ,mul_sub]
  simp only [rayX,rayY]
  rw [show invScale n * (-(U/3)*s) = -(U/3)*(invScale n*s) by ring,
    show invScale n * (-(1-U/3)*s) = -(1-U/3)*(invScale n*s) by ring, mul_assoc]

private theorem endpointMultiplier_hasDerivAt (h : ℤ) (n : ℕ) (U s : ℝ) :
    HasDerivAt (fun V => endpointMultiplier h n V s)
      (((invScale n*s/3:ℝ):ℂ) * (letterGradient true (endpointLaw h n)
        (rayX (invScale n*s) U) (rayY (invScale n*s) U) -
        letterGradient false (endpointLaw h n) (rayX (invScale n*s) U) (rayY (invScale n*s) U)) *
          relativeTentFactor (n+1) s) U :=
  ((letter_ray_hasDerivAt (endpointLaw h n) (invScale n*s) U).mul_const _).sub_const _

private theorem norm_atom_sub_one (a s : ℝ) :
    ‖fourierAtom a s-1‖ ≤ (2*Real.pi)*|a| *|s| := by
  unfold fourierAtom phaseRate
  have he : ((-2*Real.pi*a:ℝ):ℂ)*Complex.I*(s:ℂ) =
      Complex.I*((-2*Real.pi*a*s:ℝ):ℂ) := by push_cast; ring
  rw [he,Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,abs_mul,
    abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  calc
    _ ≤ 2*|(-2*Real.pi*a*s)/2| :=
      mul_le_mul_of_nonneg_left (Real.abs_sin_le_abs) (by norm_num)
    _ = _ := by
      rw [abs_div,abs_mul,abs_mul,abs_mul,abs_neg,
        abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),abs_of_nonneg Real.pi_pos.le]
      ring

private theorem norm_letter_sub_one {p : Digit → ℝ} (hp : ∀ d, 0 ≤ p d) (hs : ∑ d, p d = 1)
    (x y : ℝ) : ‖letter p x y-1‖ ≤ (2*Real.pi)*(|x|+|y|) := by
  let A (d : Digit) := fourierAtom (digitPosition false d) x
  let B (d : Digit) := fourierAtom (digitPosition true d) y
  have h (d : Digit) : ‖A d*B d-1‖ ≤ (2*Real.pi)*(|x|+|y|) := by
    rw [show A d*B d-1 = A d*(B d-1)+(A d-1) by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul, norm_fourierAtom,one_mul]
    refine (add_le_add (norm_atom_sub_one _ _) (norm_atom_sub_one _ _)).trans ?_
    have ha := (digitPosition_abs_le false d).trans (by norm_num : (3/4:ℝ) ≤ 1)
    have hb := (digitPosition_abs_le true d).trans (by norm_num : (3/4:ℝ) ≤ 1)
    have hpi : 0 ≤ 2*Real.pi := by positivity
    nlinarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ha (abs_nonneg x)) hpi,
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb (abs_nonneg y)) hpi]
  have hc : (∑ d, (p d:ℂ)) = 1 := by exact_mod_cast hs
  conv_lhs => rw [← hc]
  unfold letter
  rw [← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ d, p d*((2*Real.pi)*(|x|+|y|)) := by
      apply sum_le_sum
      intro d _
      change ‖(p d:ℂ)*A d*B d-(p d:ℂ)‖ ≤ _
      rw [show (p d:ℂ)*A d*B d-(p d:ℂ) = (p d:ℂ)*(A d*B d-1) by ring,
        norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hp d)]
      exact mul_le_mul_of_nonneg_left (h d) (hp d)
    _ = _ := by rw [← sum_mul,hs,one_mul]

private theorem invScale_eq_div (n : ℕ) : invScale n = 1/(4:ℝ)^n := by
  simp [invScale, inv_pow, one_div]

private theorem endpointTent_fourier (n : ℕ) (s : ℝ) :
    (relativeTentFactor n s : ℂ) = 𝓕 (fun x => (scaledTent ((4:ℝ)^n) x : ℂ)) s := by
  rw [fourier_scaledTent (by positivity)]
  simp [relativeTentFactor]

private theorem endpointTent_norm (n : ℕ) (s : ℝ) : ‖(relativeTentFactor n s : ℂ)‖ ≤ 1 := by
  rw [endpointTent_fourier]
  exact norm_fourier_scaledTent_le_one (by positivity) _

private theorem endpointTent_high (n : ℕ) {s : ℝ} (hs : s ≠ 0) :
    ‖(relativeTentFactor n s : ℂ)‖ ≤ ((4:ℝ)^n/|s|)^2 := by
  rw [endpointTent_fourier]
  refine ((norm_fourier_scaledTent_le (T := (4:ℝ)^n) (by positivity) hs).trans (min_le_right _ _)).trans ?_
  apply pow_le_pow_left₀ (by positivity)
  apply div_le_div_of_nonneg_left (by positivity) (abs_pos.mpr hs)
  nlinarith only [mul_le_mul_of_nonneg_right Real.two_le_pi (abs_nonneg s), abs_nonneg s]

private theorem endpointTent_low (n : ℕ) (s : ℝ) :
    ‖(relativeTentFactor n s : ℂ)-1‖ ≤ Real.pi^2 * (|s|/(4:ℝ)^n)^2 := by
  rw [endpointTent_fourier,← norm_neg,neg_sub,show |s| / (4:ℝ)^n = |s / (4:ℝ)^n| by rw [abs_div,abs_of_pos (by positivity : 0 < (4:ℝ)^n)],sq_abs]
  exact norm_one_sub_fourier_scaledTent_le (by positivity) s

private theorem ray_abs_add {s U : ℝ} (hU : U ∈ Set.Icc (0:ℝ) 3) :
    |rayX s U|+|rayY s U| = |s| := by
  have h₁ : 0 ≤ U/3 := by linarith [hU.1]
  have h₂ : 0 ≤ 1-U/3 := by linarith [hU.2]
  simp only [rayX,rayY,abs_mul,abs_neg,abs_of_nonneg h₁,abs_of_nonneg h₂]
  ring

private theorem endpointMultiplier_low (h : ℤ) (n : ℕ) {U s : ℝ}
    (hU : U ∈ Set.Icc (0:ℝ) 3) (hs : |s| ≤ (4:ℝ)^n) :
    ‖endpointMultiplier h n U s‖ ≤ (2*Real.pi + 2*Real.pi^2) * (|s|/(4:ℝ)^n) := by
  let T := (4:ℝ)^n
  let r := |s|/T
  let A := letter (endpointLaw h n) (rayX (invScale n*s) U) (rayY (invScale n*s) U)
  let B := (relativeTentFactor (n+1) s:ℂ)
  let C := (relativeTentFactor n s:ℂ)
  have hr : 0 ≤ r := by dsimp [r,T]; positivity
  have hr₁ : r ≤ 1 := (div_le_one (by dsimp [T]; positivity)).mpr hs
  have hp := endpointLaw_probability h
  have hA : ‖A-1‖ ≤ (2*Real.pi)*r := by
    have hh := norm_letter_sub_one (hp.1 n) (hp.2 n) (rayX (invScale n*s) U) (rayY (invScale n*s) U)
    rw [ray_abs_add hU] at hh
    change ‖A-1‖ ≤ (2*Real.pi)*|invScale n*s| at hh
    rw [show |invScale n*s| = r by
      dsimp [r,T]; rw [invScale_eq_div,abs_mul,abs_of_nonneg (by positivity),one_div_mul_eq_div]] at hh
    exact hh
  have hB : ‖B-1‖ ≤ Real.pi^2*r^2 := by
    refine (endpointTent_low (n+1) s).trans ?_
    unfold r T
    rw [pow_succ (4:ℝ) n,← div_div]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (div_le_self (by positivity) (by norm_num)) 2) (sq_nonneg _)
  have hC := endpointTent_low n s
  change ‖A*B-C‖ ≤ (2*Real.pi + 2*Real.pi^2)*r
  rw [show A*B-C = (A-1)*B+(B-1)-(C-1) by ring]
  refine (norm_sub_le _ _).trans ?_
  have hsum := (norm_add_le ((A-1)*B) (B-1)).trans
    (add_le_add (show ‖(A-1)*B‖ ≤ (2*Real.pi)*r by
      rw [norm_mul]
      exact (mul_le_mul hA (endpointTent_norm (n+1) s) (norm_nonneg _) (by positivity)).trans_eq (mul_one _)) hB)
  change ‖C-1‖ ≤ Real.pi^2*r^2 at hC
  nlinarith only [hsum,hC,mul_nonneg hr (sub_nonneg.mpr hr₁),
    mul_nonneg (sq_nonneg Real.pi) (mul_nonneg hr (sub_nonneg.mpr hr₁))]

private theorem endpointMultiplier_high (h : ℤ) (n : ℕ) (U : ℝ) {s : ℝ} (hs : s ≠ 0) :
    ‖endpointMultiplier h n U s‖ ≤ 17*((4:ℝ)^n/|s|)^2 := by
  unfold endpointMultiplier
  apply (norm_sub_le _ _).trans
  rw [norm_mul]
  have hp := endpointLaw_probability h
  have hh := add_le_add (mul_le_mul (norm_letter_le (hp.1 n) (hp.2 n) (rayX (invScale n*s) U) (rayY (invScale n*s) U))
      (endpointTent_high (n+1) hs) (norm_nonneg _) zero_le_one) (endpointTent_high n hs)
  exact hh.trans_eq (by rw [one_mul,pow_succ]; ring)

private theorem endpointMultiplier_deriv_bound (h : ℤ) (n : ℕ) (U s : ℝ) :
    ‖deriv (fun V => endpointMultiplier h n V s) U‖ ≤
      (4*Real.pi)*(|s|/(4:ℝ)^n)*‖(relativeTentFactor (n+1) s:ℂ)‖ := by
  have hp := endpointLaw_probability h
  rw [(endpointMultiplier_hasDerivAt h n U s).deriv,norm_mul,norm_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_div,abs_mul,invScale_eq_div,
    abs_of_pos (by positivity : 0 < 1/(4:ℝ)^n),abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3)]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  let x := rayX ((1/(4:ℝ)^n)*s) U
  let y := rayY ((1/(4:ℝ)^n)*s) U
  have hh := (norm_sub_le (letterGradient true (endpointLaw h n) x y)
    (letterGradient false (endpointLaw h n) x y)).trans (add_le_add
    (norm_letterGradient_le (hp.1 n) (hp.2 n) true x y)
    (norm_letterGradient_le (hp.1 n) (hp.2 n) false x y))
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left hh (by positivity)
    _ = Real.pi*(|s|/(4:ℝ)^n) := by ring
    _ ≤ _ := by linarith only [mul_nonneg Real.pi_pos.le (show 0 ≤ |s|/(4:ℝ)^n by positivity)]

def endpointFrequencyWeight (n : ℕ) (s : ℝ) : ℝ :=
  if |s| ≤ (4:ℝ)^n then |s|/(4:ℝ)^n else ((4:ℝ)^n/|s|)^2

private theorem endpointFrequencyWeight_nonneg (n : ℕ) (s : ℝ) : 0 ≤ endpointFrequencyWeight n s := by
  unfold endpointFrequencyWeight
  split <;> positivity

def multiplierConstant : ℝ := 17+64*Real.pi+2*Real.pi^2

theorem multiplierConstant_pos : 0 < multiplierConstant := by unfold multiplierConstant; positivity

private theorem endpointMultiplier_bounds (h : ℤ) (n : ℕ) {U s : ℝ} (hU : U ∈ Set.Icc (0:ℝ) 3) :
    ‖endpointMultiplier h n U s‖ ≤ multiplierConstant*endpointFrequencyWeight n s ∧
    ‖deriv (fun V => endpointMultiplier h n V s) U‖ ≤
      multiplierConstant*(1+|s|)*endpointFrequencyWeight n s := by
  let T : ℝ := 4^n
  have hT₀ : 0 < T := by dsimp [T]; positivity
  have hT₁ : 1 ≤ T := by dsimp [T]; exact one_le_pow₀ (by norm_num)
  have hc : 0 ≤ multiplierConstant := multiplierConstant_pos.le
  have hp : 0 ≤ Real.pi := Real.pi_pos.le
  have hl : 4*Real.pi ≤ multiplierConstant*(1+|s|) := by
    have h₀ : 4*Real.pi ≤ multiplierConstant := by
      unfold multiplierConstant; linarith only [sq_nonneg Real.pi, Real.pi_pos.le]
    exact h₀.trans (le_mul_of_one_le_right hc (by linarith [abs_nonneg s]))
  by_cases hs : |s| ≤ (4:ℝ)^n
  · rw [endpointFrequencyWeight,ite_eq_left hs]
    constructor
    · exact (endpointMultiplier_low h n hU hs).trans
        (mul_le_mul_of_nonneg_right (by unfold multiplierConstant; linarith) (by positivity))
    · refine (endpointMultiplier_deriv_bound h n U s).trans ?_
      refine (mul_le_mul_of_nonneg_left (endpointTent_norm (n+1) s) (by positivity)).trans ?_
      rw [mul_one]
      exact mul_le_mul_of_nonneg_right hl (by positivity)
  · have hs₀ : s ≠ 0 := fun he => hs (by simp [he])
    have hz := sq_nonneg (T/|s|)
    rw [endpointFrequencyWeight,ite_eq_right hs]
    constructor
    · refine (endpointMultiplier_high h n U hs₀).trans (mul_le_mul_of_nonneg_right ?_ hz)
      unfold multiplierConstant
      linarith only [sq_nonneg Real.pi, Real.pi_pos.le]
    · refine (endpointMultiplier_deriv_bound h n U s).trans ?_
      have hh := mul_le_mul_of_nonneg_left (endpointTent_high (n+1) hs₀)
        (show 0 ≤ (4*Real.pi)*(|s|/T) by positivity)
      rw [show ((4:ℝ)^(n+1)/|s|)^2 = 16*(T/|s|)^2 by rw [pow_succ' (4:ℝ) n]; change (4*T/|s|)^2 = _; ring] at hh
      refine hh.trans ?_
      rw [show (4*Real.pi)*(|s|/T)*(16*(T/|s|)^2) =
        (64*Real.pi*(|s|/T))*(T/|s|)^2 by ring]
      apply mul_le_mul_of_nonneg_right _ hz
      have hdiv : |s|/T ≤ |s| := div_le_self (abs_nonneg s) hT₁
      refine (mul_le_mul_of_nonneg_left hdiv (by positivity : 0 ≤ 64*Real.pi)).trans ?_
      have hb : 64*Real.pi ≤ multiplierConstant := by unfold multiplierConstant; linarith only [sq_nonneg Real.pi, Real.pi_pos.le]
      exact mul_le_mul hb (by linarith) (abs_nonneg s) hc

def endpointFrequencyEnergy (e : Bool) (h : ℤ) (n : ℕ) (U s : ℝ) : ℝ :=
  if e then ‖deriv (fun V => endpointSymbolDiff h n V s) U‖^2 else ‖endpointSymbolDiff h n U s‖^2

theorem endpointFrequencyEnergy_pointwise (e : Bool) (h : ℤ) (n : ℕ)
    {U s : ℝ} (hU : U ∈ Set.Icc (0:ℝ) 3) :
    endpointFrequencyEnergy e h n U s ≤
      3*multiplierConstant^2*(if e then (1+|s|)^2 else 1) * endpointFrequencyWeight n s ^2 *
        jetEnergy (endpointLaw h) n (rayX s U) (rayY s U) := by
  let p := endpointLaw h
  let X := ‖transform p n (rayX s U) (rayY s U)‖
  let Y := ‖gradient false p n (rayX s U) (rayY s U)‖
  let Z := ‖gradient true p n (rayX s U) (rayY s U)‖
  let C := multiplierConstant
  let W := endpointFrequencyWeight n s
  let R := 1+|s|
  have hX : 0 ≤ X := norm_nonneg _
  have hY : 0 ≤ Y := norm_nonneg _
  have hZ : 0 ≤ Z := norm_nonneg _
  have hC : 0 ≤ C := multiplierConstant_pos.le
  have hW : 0 ≤ W := endpointFrequencyWeight_nonneg n s
  have hR : 0 ≤ R := by dsimp [R]; positivity
  obtain ⟨h₀,h₁⟩ := endpointMultiplier_bounds h n hU
  cases e
  · change ‖endpointSymbolDiff h n U s‖^2 ≤ 3*C^2*1*W^2*(X^2+Y^2+Z^2)
    rw [endpointSymbolDiff_factor,norm_mul]
    change (X*‖endpointMultiplier h n U s‖)^2 ≤ _
    have hm : X*‖endpointMultiplier h n U s‖ ≤ X*(C*W) := mul_le_mul_of_nonneg_left h₀ hX
    refine (pow_le_pow_left₀ (by positivity) hm 2).trans ?_
    calc
      _ = C^2*W^2*X^2 := by ring
      _ ≤ C^2*W^2*(3*(X^2+Y^2+Z^2)) :=
        mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg X,sq_nonneg Y,sq_nonneg Z]) (by positivity)
      _ = _ := by ring
  · let F (V : ℝ) := transform p n (rayX s V) (rayY s V)
    let M (V : ℝ) := endpointMultiplier h n V s
    let D := ((s/3:ℝ):ℂ)*(gradient true p n (rayX s U) (rayY s U) -
      gradient false p n (rayX s U) (rayY s U))
    have hD : ‖D‖ ≤ R*(Y+Z) := by
      dsimp only [D]
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_pos (by norm_num : (0:ℝ)<3)]
      exact mul_le_mul (by dsimp [R]; linarith [abs_nonneg s])
        ((norm_sub_le _ _).trans_eq (add_comm _ _)) (by positivity) hR
    have hfE : (fun V => endpointSymbolDiff h n V s) = fun V => F V*M V :=
      funext fun V => endpointSymbolDiff_factor h n V s
    have hf := (transform_ray_hasDerivAt p n s U).mul (endpointMultiplier_hasDerivAt h n U s)
    have hm := (endpointMultiplier_hasDerivAt h n U s).deriv
    change ‖deriv (fun V => endpointSymbolDiff h n V s) U‖^2 ≤ 3*C^2*R^2*W^2*(X^2+Y^2+Z^2)
    rw [hfE]
    change ‖deriv (F*M) U‖^2 ≤ _
    rw [show deriv (F*M) U = _ from hf.deriv,← hm]
    change ‖D*M U+F U*deriv M U‖^2 ≤ _
    have hsum : ‖D*M U+F U*deriv M U‖ ≤ ‖D‖*‖M U‖+X*‖deriv M U‖ := by
      have hh := norm_add_le (D*M U) (F U*deriv M U)
      rw [norm_mul D (M U),norm_mul (F U) (deriv M U)] at hh
      exact hh
    have h' : ‖D*M U+F U*deriv M U‖ ≤ C*R*W*(X+Y+Z) := by
      refine (hsum.trans (add_le_add (mul_le_mul hD h₀ (norm_nonneg _) (mul_nonneg hR (add_nonneg hY hZ)))
        (mul_le_mul_of_nonneg_left h₁ hX))).trans_eq ?_
      change R*(Y+Z)*(C*W)+X*(C*R*W) = _
      ring
    refine (pow_le_pow_left₀ (norm_nonneg _) h' 2).trans ?_
    calc
      _ = C^2*R^2*W^2*(X+Y+Z)^2 := by ring
      _ ≤ C^2*R^2*W^2*(3*(X^2+Y^2+Z^2)) := mul_le_mul_of_nonneg_left
        (by nlinarith only [sq_nonneg (X-Y),sq_nonneg (X-Z),sq_nonneg (Y-Z)]) (by positivity)
      _ = _ := by ring

theorem endpointFrequencyEnergy_continuous (e : Bool) (h : ℤ) (n : ℕ) :
    Continuous (Function.uncurry (endpointFrequencyEnergy e h n)) := by
  let p := endpointLaw h
  let A (w : ℝ × ℝ) := (rayX w.2 w.1,rayY w.2 w.1)
  let J (k : ℕ) (w : ℝ × ℝ) := transform p k (rayX w.2 w.1) (rayY w.2 w.1)
  let D (k : ℕ) (w : ℝ × ℝ) := ((w.2/3:ℝ):ℂ)*(gradient true p k (rayX w.2 w.1) (rayY w.2 w.1) -
    gradient false p k (rayX w.2 w.1) (rayY w.2 w.1))
  let S (k : ℕ) (w : ℝ × ℝ) := (relativeTentFactor k w.2 : ℂ)
  have hA : Continuous A := by dsimp only [A,rayX,rayY]; fun_prop
  have hJ (k : ℕ) : Continuous (J k) := by
    have hT : Continuous (transform p k).uncurry := continuous_Fourier_uncurry _ _
    change Continuous ((transform p k).uncurry ∘ A)
    exact hT.comp hA
  have hD (k : ℕ) : Continuous (D k) := by
    have hc (b : Bool) : Continuous ((gradient b p k).uncurry ∘ A) := by
      have hT : Continuous (gradient b p k).uncurry := continuous_Fourier_uncurry _ _
      exact hT.comp hA
    exact (show Continuous (fun w : ℝ × ℝ => ((w.2/3:ℝ):ℂ)) by fun_prop).mul ((hc true).sub (hc false))
  have hS (k : ℕ) : Continuous (S k) := by unfold S relativeTentFactor; fun_prop
  cases e
  · change Continuous (fun w : ℝ × ℝ => ‖J (n+1) w*S (n+1) w-J n w*S n w‖^2)
    exact (((hJ _).mul (hS _)).sub ((hJ _).mul (hS _))).norm.pow 2
  · have hd (k : ℕ) (U s : ℝ) :
        HasDerivAt (fun V => endpointSymbol h k V s) (D k (U,s)*S k (U,s)) U :=
      (transform_ray_hasDerivAt p k s U).mul_const _
    have he (U s : ℝ) : deriv (fun V => endpointSymbolDiff h n V s) U =
        D (n+1) (U,s)*S (n+1) (U,s)-D n (U,s)*S n (U,s) :=
      ((hd (n+1) U s).sub (hd n U s)).deriv
    change Continuous (fun w : ℝ × ℝ => ‖deriv (fun V => endpointSymbolDiff h n V w.2) w.1‖^2)
    simp_rw [he]
    exact (((hD _).mul (hS _)).sub ((hD _).mul (hS _))).norm.pow 2

end Favard.TiltedPositiveAngular
