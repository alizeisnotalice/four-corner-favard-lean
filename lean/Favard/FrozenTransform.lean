import Favard.FrozenSpace
import Favard.FrozenSymbol

/-! Identification of the Fourier symbol of the frozen real-space tail kernel. -/

noncomputable section
open MeasureTheory Finset Set
open scoped FourierTransform
namespace Favard

private theorem rawPrefix_average_complex (l : ℕ) (f : ℝ → ℂ) :
    (kernelScale l : ℂ) * (∑ w : DifferenceWord l, f (differencePrefix w)) =
      ∑ w : DiffWord l, (diffPrefixWeight l w : ℂ) * f (diffPrefixCenter l w) := by
  apply Complex.ext
  · rw [← Complex.reCLM_apply, ← Complex.reCLM_apply]
    simp only [← Complex.real_smul, map_sum, map_smul]
    simp only [Complex.reCLM_apply, smul_eq_mul]
    simpa [differencePrefix, kernelScale] using
      differencePrefix_prefix_average l 0 (fun x => (f x).re)
  · rw [← Complex.imCLM_apply, ← Complex.imCLM_apply]
    simp only [← Complex.real_smul, map_sum, map_smul]
    simp only [Complex.imCLM_apply, smul_eq_mul]
    simpa [differencePrefix, kernelScale] using
      differencePrefix_prefix_average l 0 (fun x => (f x).im)

private theorem digitFourier_eq_rawPrefix (l : ℕ) (s : ℝ) :
    digitFourier l s = (kernelScale l : ℂ) * (∑ w : DifferenceWord l, fourierAtom (differencePrefix w) s) :=
  (rawPrefix_average_complex l (fun x => fourierAtom x s)).symm

private theorem fourier_eq_fourierAtom (f : ℝ → ℂ) (s : ℝ) :
    𝓕 f s = ∫ x, fourierAtom x s * f x := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  refine congrArg (fun h : ℝ → ℂ => ∫ x, h x) ?_
  funext x
  simp only [fourierAtom, phaseRate, smul_eq_mul]
  congr 2
  push_cast
  ring

private theorem fourierAtom_mul (a x s : ℝ) : fourierAtom (a*x) s = fourierAtom x (a*s) := by
  unfold fourierAtom phaseRate
  congr 1
  push_cast
  ring

private theorem integrable_shiftedTent_atom {T : ℝ} (hT : 0 < T) (s c : ℝ) :
    Integrable (fun x => fourierAtom x s * (scaledTent T (x+c) : ℂ)) := by
  have ht : Continuous tent := (continuous_const.sub continuous_id.abs).max continuous_const
  have hc : Continuous (fun x => fourierAtom x s * (scaledTent T (x+c) : ℂ)) := by
    unfold fourierAtom phaseRate scaledTent
    fun_prop
  refine hc.integrable_of_hasCompactSupport (HasCompactSupport.intro
    (isCompact_Icc (a := -1/T-c) (b := 1/T-c)) ?_)
  intro x hx
  have h : 1 ≤ |T*(x+c)| := by
    rw [abs_mul, abs_of_pos hT, mul_comm]
    refine (div_le_iff₀ hT).mp (le_of_not_ge fun hh => hx ?_)
    obtain ⟨h₁,h₂⟩ := abs_le.mp hh
    exact ⟨by rw [neg_div]; linarith, by linarith⟩
  simp only [scaledTent, tent, max_eq_right (sub_nonpos.mpr h), mul_zero, Complex.ofReal_zero]

private theorem fourier_scaledTent_translate (T s c : ℝ) :
    𝓕 (fun x => (scaledTent T (x+c) : ℂ)) s =
      fourierAtom (-c) s * 𝓕 (fun x => (scaledTent T x : ℂ)) s := by
  rw [fourier_eq_fourierAtom, fourier_eq_fourierAtom, ← integral_const_mul]
  let F (x : ℝ) := fourierAtom (-c) s * (fourierAtom x s * (scaledTent T x : ℂ))
  have he (x : ℝ) : fourierAtom x s * (scaledTent T (x+c) : ℂ) = F (x+c) := by
    dsimp only [F]
    rw [← mul_assoc, ← fourierAtom_add, show -c + (x+c) = x by ring]
  simp_rw [he]
  exact integral_add_right_eq_self F c

/-- The real-space frozen average has the prescribed product Fourier symbol. -/
theorem fourier_frozenTail (l : ℕ) (z s : ℝ) :
    𝓕 (fun x => (frozenTail l z x : ℂ)) s = frozenSymbol l z s := by
  let r : ℂ := kernelScale l
  let T : ℝ := (4:ℝ)^l
  let K := 𝓕 (fun x => (scaledTent T x : ℂ)) s
  let c (v w : DifferenceWord l) := (1-z)*differencePrefix v + z*differencePrefix w
  let term (v w : DifferenceWord l) (x : ℝ) :=
    fourierAtom x s * (scaledTent T (x+c v w) : ℂ)
  let a (v : DifferenceWord l) := fourierAtom (differencePrefix v) (-(1-z)*s)
  let b (w : DifferenceWord l) := fourierAtom (differencePrefix w) (-z*s)
  have hT : 0 < T := by dsimp [T]; positivity
  have hint (v w : DifferenceWord l) : Integrable (term v w) :=
    integrable_shiftedTent_atom hT s (c v w)
  have hpoint (x : ℝ) : fourierAtom x s * (frozenTail l z x : ℂ) =
      r^2 * ∑ v : DifferenceWord l, ∑ w : DifferenceWord l, term v w x := by
    unfold frozenTail
    push_cast
    rw [mul_left_comm (fourierAtom x s)]
    simp only [r, T, term, c, mul_sum, add_assoc]
  have hshift (v w : DifferenceWord l) : fourierAtom (-(c v w)) s = a v * b w := by
    dsimp only [c, a, b]
    rw [show -((1-z)*differencePrefix v + z*differencePrefix w) =
      -(1-z)*differencePrefix v + (-z)*differencePrefix w by ring,
      fourierAtom_add, fourierAtom_mul, fourierAtom_mul]
  have hterm (v w : DifferenceWord l) : (∫ x, term v w x) = (a v * b w) * K := by
    dsimp only [term]
    rw [← fourier_eq_fourierAtom, fourier_scaledTent_translate, hshift]
  have hsum (v : DifferenceWord l) :
      (∫ x, ∑ w : DifferenceWord l, term v w x) = ∑ w : DifferenceWord l, (a v * b w) * K := by
    rw [integral_finsetSum _ (fun w _ => hint v w)]
    simp_rw [hterm]
  rw [fourier_eq_fourierAtom]
  simp_rw [hpoint]
  rw [integral_const_mul, integral_finsetSum _ (fun v _ => integrable_finsetSum _ (fun w _ => hint v w))]
  simp_rw [hsum, ← sum_mul, ← mul_sum]
  rw [← sum_mul]
  have ha : r * ∑ v : DifferenceWord l, a v = digitFourier l ((1-z)*s) := by
    dsimp only [r, a]
    rw [← digitFourier_eq_rawPrefix, neg_mul, digitFourier_neg]
  have hb : r * ∑ w : DifferenceWord l, b w = digitFourier l (-z*s) :=
    (digitFourier_eq_rawPrefix l (-z*s)).symm
  change r^2 * (((∑ v : DifferenceWord l, a v) * ∑ w : DifferenceWord l, b w) * K) =
    K * (digitFourier l ((1-z)*s) * digitFourier l (-z*s))
  rw [← ha, ← hb]
  ring

end Favard
