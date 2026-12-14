import Favard.DigitFourier
import Favard.TentTransform

/-! The Fourier multiplier estimate for successive frozen tail kernels. -/

noncomputable section
open Finset
open scoped FourierTransform
namespace Favard

/-- The Fourier factor for one additional symmetric Cantor difference digit. -/
def digitStepFactor (l : ℕ) (s : ℝ) : ℝ :=
  Real.cos (3 * Real.pi * (s/(4:ℝ)^(l+1)))^2

private theorem digitStepFactor_eq_sum (l : ℕ) (s : ℝ) :
    (∑ d : Fin 3, (diffDigitWeight d : ℂ) *
      fourierAtom (3*((d.val:ℝ)-1)*(4:ℝ)⁻¹^(l+1)) s) = (digitStepFactor l s : ℂ) := by
  let θ := 3 * Real.pi * (s/(4:ℝ)^(l+1))
  have hd (d : Fin 3) : fourierAtom (3*((d.val:ℝ)-1)*(4:ℝ)⁻¹^(l+1)) s =
      Complex.exp ((↑((1-(d.val:ℝ))*(2*θ)) : ℂ) * Complex.I) := by
    unfold fourierAtom phaseRate θ
    rw [inv_pow]
    push_cast
    congr 1
    ring
  simp_rw [hd]
  change _ = ((Real.cos θ ^ 2 : ℝ) : ℂ)
  norm_num [Fin.sum_univ_succ, diffDigitWeight]
  rw [show -(2*(θ : ℂ)*Complex.I) = -(2*(θ : ℂ))*Complex.I by ring]
  simp only [Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, Complex.cos_two_mul, ← Complex.ofReal_cos]
  ring

/-- Appending a digit multiplies the prefix Fourier transform by the cosine square. -/
theorem digitFourier_succ_factor (l : ℕ) (s : ℝ) :
    digitFourier (l+1) s = digitFourier l s * (digitStepFactor l s : ℂ) := by
  rw [← digitStepFactor_eq_sum]
  change (∑ a : DiffWord l × Fin 3, (diffPrefixWeight (l+1) a : ℂ)*_) = _
  rw [Fintype.sum_prod_type]
  unfold digitFourier
  rw [sum_mul]
  refine sum_congr rfl fun w _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun d _ => ?_
  rw [diffPrefixWeight, diffPrefixCenter_succ, fourierAtom_add, Complex.ofReal_mul]
  ring

/-- The finite difference Fourier sum is even. -/
theorem digitFourier_neg (l : ℕ) (s : ℝ) : digitFourier l (-s) = digitFourier l s := by
  induction l with
  | zero => simp [digitFourier, fourierAtom, phaseRate, diffPrefixWeight, diffPrefixCenter, diffPrefixCode]
  | succ l ih =>
    rw [digitFourier_succ_factor, digitFourier_succ_factor, ih]
    simp only [digitStepFactor, neg_div, mul_neg, Real.cos_neg]

theorem norm_digitStepFactor_le_one (l : ℕ) (s : ℝ) : ‖(digitStepFactor l s : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact Real.cos_sq_le_one _

theorem norm_digitStepFactor_sub_one_le (l : ℕ) (s : ℝ) :
    ‖(digitStepFactor l s : ℂ) - 1‖ ≤ (3*Real.pi)^2 * (s/(4:ℝ)^(l+1))^2 := by
  let θ := 3 * Real.pi * (s/(4:ℝ)^(l+1))
  have he : digitStepFactor l s - 1 = -(Real.sin θ)^2 := by
    change Real.cos θ ^ 2 - 1 = _
    linarith only [Real.sin_sq_add_cos_sq θ]
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub, he, Complex.norm_real, Real.norm_eq_abs,
    abs_neg, abs_of_nonneg (sq_nonneg _), ← mul_pow]
  exact Real.sin_sq_le_sq

private def tentSymbol (l : ℕ) (s : ℝ) : ℂ :=
  𝓕 (fun x => (scaledTent ((4:ℝ)^l) x : ℂ)) s

/-- The Fourier symbol of the tent against the two frozen digit tails. -/
def frozenSymbol (l : ℕ) (z s : ℝ) : ℂ :=
  (𝓕 (fun x => (scaledTent ((4:ℝ)^l) x : ℂ)) s) *
    (digitFourier l ((1-z)*s) * digitFourier l (-z*s))

/-- The frozen symbol is continuous in the frequency variable. -/
theorem continuous_frozenSymbol (l : ℕ) (z : ℝ) : Continuous (frozenSymbol l z) := by
  have hd : Continuous (digitFourier l) := continuous_iff_continuousAt.mpr
    (fun s => (digitFourier_hasDerivAt l s).continuousAt)
  have ht : Continuous (tentSymbol l) := by
    unfold tentSymbol
    simp_rw [fourier_scaledTent (by positivity : 0 < (4:ℝ)^l)]
    fun_prop
  exact ht.mul ((hd.comp (by fun_prop)).mul (hd.comp (by fun_prop)))

private def frozenStep (l : ℕ) (z s : ℝ) : ℂ :=
  tentSymbol (l+1) s * ((digitStepFactor l ((1-z)*s) : ℂ) * (digitStepFactor l (-z*s) : ℂ)) -
    tentSymbol l s

private theorem frozenSymbol_succ_sub (l : ℕ) (z s : ℝ) :
    frozenSymbol (l+1) z s - frozenSymbol l z s =
      frozenStep l z s * (digitFourier l ((1-z)*s) * digitFourier l (-z*s)) := by
  unfold frozenSymbol frozenStep tentSymbol
  rw [digitFourier_succ_factor, digitFourier_succ_factor]
  ring

private theorem norm_mul_sub_one_le {a b : ℂ} (ha : ‖a‖ ≤ 1) :
    ‖a*b - 1‖ ≤ ‖a-1‖ + ‖b-1‖ := by
  rw [show a*b-1 = (a-1)+a*(b-1) by ring]
  calc
    _ ≤ ‖a-1‖ + ‖a*(b-1)‖ := norm_add_le _ _
    _ ≤ _ := by
      rw [norm_mul]
      exact add_le_add le_rfl (mul_le_of_le_one_left (norm_nonneg (b-1)) ha)

private theorem sq_scaled_succ_le (l : ℕ) (a s : ℝ) (ha : |a| ≤ 1) :
    ((a*s)/(4:ℝ)^(l+1))^2 ≤ (s/(4:ℝ)^l)^2 := by
  have he : (a*s)/(4:ℝ)^(l+1) = (a/4)*(s/(4:ℝ)^l) := by
    rw [pow_succ, div_mul_eq_div_div]
    ring
  have ha' : a^2 ≤ 1 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) ha 2
    simpa only [sq_abs, one_pow] using h
  rw [he, mul_pow]
  have h : (a/4)^2 ≤ 1 := by rw [div_pow]; norm_num; linarith
  exact mul_le_of_le_one_left (sq_nonneg _) h

private theorem norm_frozenStep_le_low (l : ℕ) {z : ℝ} (hz : z ∈ Set.Icc (0:ℝ) 1) (s : ℝ) :
    ‖frozenStep l z s‖ ≤ (20*Real.pi^2) * (s/(4:ℝ)^l)^2 := by
  let a : ℂ := tentSymbol (l+1) s
  let b : ℂ := digitStepFactor l ((1-z)*s)
  let c : ℂ := digitStepFactor l (-z*s)
  let d : ℂ := tentSymbol l s
  have ha : ‖a‖ ≤ 1 := norm_fourier_scaledTent_le_one (by positivity) s
  have hb : ‖b‖ ≤ 1 := norm_digitStepFactor_le_one l _
  have ha1 : ‖a-1‖ ≤ Real.pi^2 * (s/(4:ℝ)^l)^2 := by
    rw [norm_sub_rev]
    exact (norm_one_sub_fourier_scaledTent_le (T := (4:ℝ)^(l+1)) (by positivity) s).trans
      (mul_le_mul_of_nonneg_left (by simpa only [one_mul] using sq_scaled_succ_le l 1 s (by norm_num))
        (sq_nonneg _))
  have hb1 : ‖b-1‖ ≤ (3*Real.pi)^2 * (s/(4:ℝ)^l)^2 :=
    (norm_digitStepFactor_sub_one_le l _).trans
      (mul_le_mul_of_nonneg_left (sq_scaled_succ_le l (1-z) s (by rw [abs_of_nonneg (by linarith [hz.2])]; linarith [hz.1]))
        (sq_nonneg _))
  have hc1 : ‖c-1‖ ≤ (3*Real.pi)^2 * (s/(4:ℝ)^l)^2 :=
    (norm_digitStepFactor_sub_one_le l _).trans
      (mul_le_mul_of_nonneg_left (sq_scaled_succ_le l (-z) s (by rw [abs_neg, abs_of_nonneg hz.1]; exact hz.2))
        (sq_nonneg _))
  have hd1 : ‖1-d‖ ≤ Real.pi^2 * (s/(4:ℝ)^l)^2 :=
    norm_one_sub_fourier_scaledTent_le (by positivity) s
  change ‖a*(b*c)-d‖ ≤ _
  calc
    _ = ‖(a*(b*c)-1)+(1-d)‖ := by congr 1; ring
    _ ≤ ‖a*(b*c)-1‖ + ‖1-d‖ := norm_add_le _ _
    _ ≤ (‖a-1‖ + (‖b-1‖ + ‖c-1‖)) + ‖1-d‖ :=
      add_le_add ((norm_mul_sub_one_le ha).trans (add_le_add le_rfl (norm_mul_sub_one_le hb))) le_rfl
    _ ≤ (Real.pi^2 * (s/(4:ℝ)^l)^2 + ((3*Real.pi)^2 * (s/(4:ℝ)^l)^2 +
        (3*Real.pi)^2 * (s/(4:ℝ)^l)^2)) + Real.pi^2 * (s/(4:ℝ)^l)^2 :=
      add_le_add (add_le_add ha1 (add_le_add hb1 hc1)) hd1
    _ = _ := by ring

private theorem norm_tentSymbol_le_high (l : ℕ) {s : ℝ} (hs : s ≠ 0) :
    ‖tentSymbol l s‖ ≤ ((4:ℝ)^l/|s|)^2 := by
  refine ((norm_fourier_scaledTent_le (T := (4:ℝ)^l) (by positivity) hs).trans (min_le_right _ _)).trans ?_
  refine pow_le_pow_left₀ (by positivity) ?_ _
  exact div_le_div_of_nonneg_left (by positivity) (abs_pos.mpr hs)
    (le_mul_of_one_le_left (abs_nonneg _) (by linarith [Real.two_le_pi]))

private theorem norm_frozenStep_le_high (l : ℕ) (z : ℝ) {s : ℝ} (hs : s ≠ 0) :
    ‖frozenStep l z s‖ ≤ (20*Real.pi^2) * ((4:ℝ)^l/|s|)^2 := by
  have hstep : ‖(digitStepFactor l ((1-z)*s) : ℂ) * (digitStepFactor l (-z*s) : ℂ)‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg (digitStepFactor l ((1-z)*s) : ℂ))
      (norm_digitStepFactor_le_one l (-z*s))).trans (norm_digitStepFactor_le_one l ((1-z)*s))
  have ha := norm_tentSymbol_le_high (l+1) hs
  rw [show (4:ℝ)^(l+1)/|s| = 4*((4:ℝ)^l/|s|) by rw [pow_succ']; ring] at ha
  unfold frozenStep
  calc
    _ ≤ ‖tentSymbol (l+1) s * ((digitStepFactor l ((1-z)*s) : ℂ) * (digitStepFactor l (-z*s) : ℂ))‖ +
        ‖tentSymbol l s‖ := norm_sub_le _ _
    _ ≤ ‖tentSymbol (l+1) s‖ + ‖tentSymbol l s‖ := by
      rw [norm_mul]
      exact add_le_add (mul_le_of_le_one_right (norm_nonneg (tentSymbol (l+1) s)) hstep) le_rfl
    _ ≤ 17 * ((4:ℝ)^l/|s|)^2 := by nlinarith only [ha, norm_tentSymbol_le_high l hs]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith [Real.two_le_pi]) (sq_nonneg _)

/-- The two frozen symbols agree at frequency zero. -/
theorem frozenSymbol_succ_sub_zero (l : ℕ) (z : ℝ) : frozenSymbol (l+1) z 0 - frozenSymbol l z 0 = 0 := by
  rw [frozenSymbol_succ_sub]
  unfold frozenStep tentSymbol
  rw [fourier_scaledTent (by positivity), fourier_scaledTent (by positivity)]
  simp [digitStepFactor]

/-- The frozen-symbol difference bound at every frequency. -/
theorem norm_frozenSymbol_succ_sub_le (l : ℕ) {z : ℝ} (hz : z ∈ Set.Icc (0:ℝ) 1) (s : ℝ) :
    ‖frozenSymbol (l+1) z s - frozenSymbol l z s‖ ≤
      (20*Real.pi^2) * min ((|s|/(4:ℝ)^l)^2) (((4:ℝ)^l/|s|)^2) *
        (‖digitFourier l ((1-z)*s)‖ * ‖digitFourier l (-z*s)‖) := by
  by_cases hs : s = 0
  · simp [hs, frozenSymbol_succ_sub_zero]
  rw [frozenSymbol_succ_sub, norm_mul, norm_mul]
  refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  rw [mul_min_of_nonneg _ _ (by positivity : 0 ≤ 20*Real.pi^2)]
  refine le_min ?_ (norm_frozenStep_le_high l z hs)
  have h := norm_frozenStep_le_low l hz s
  simpa only [div_pow, sq_abs] using h

/-- The squared frozen-symbol difference has the fourth-power multiplier of equation (6). -/
theorem norm_frozenSymbol_succ_sub_sq_le (l : ℕ) {z : ℝ} (hz : z ∈ Set.Icc (0:ℝ) 1) (s : ℝ) :
    ‖frozenSymbol (l+1) z s - frozenSymbol l z s‖^2 ≤
      (20*Real.pi^2)^2 * min ((|s|/(4:ℝ)^l)^4) (((4:ℝ)^l/|s|)^4) *
        (‖digitFourier l ((1-z)*s)‖^2 * ‖digitFourier l (-z*s)‖^2) := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_frozenSymbol_succ_sub_le l hz s) 2
  have hmin := min_pow_of_nonneg (sq_nonneg (|s|/(4:ℝ)^l)) (sq_nonneg ((4:ℝ)^l/|s|)) 2
  simpa only [mul_pow, hmin, ← pow_mul] using h

end Favard
