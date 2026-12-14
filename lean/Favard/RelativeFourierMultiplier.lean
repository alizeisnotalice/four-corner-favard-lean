import Favard.RelativeFourierProduct

/-! Derivatives with respect to the frozen angular parameter. The fine
triangle scale does not depend on this parameter. -/
noncomputable section
open Set
open scoped FourierTransform
namespace Favard

def relativeTentFactor (k : ℕ) (s : ℝ) := Real.sinc (Real.pi*(s/(4:ℝ)^k))^2

def relativeMultiplier (k : ℕ) (z s : ℝ) :=
  relativeTentFactor (k+1) s * (digitStepFactor k ((1-z)*s) * digitStepFactor k (z*s)) -
    relativeTentFactor k s

theorem frozen_increment_factor (k : ℕ) (z s : ℝ) :
    frozenSymbol (k+1) z s - frozenSymbol k z s = (relativeMultiplier k z s : ℂ) *
      (digitFourier k ((1-z)*s)*digitFourier k (z*s)) := by
  unfold frozenSymbol relativeMultiplier relativeTentFactor
  simp only [fourier_scaledTent (by positivity : 0 < (4:ℝ)^(k+1)),
    fourier_scaledTent (by positivity : 0 < (4:ℝ)^k), neg_mul, digitFourier_neg]
  rw [digitFourier_succ_factor, digitFourier_succ_factor]
  push_cast
  ring

private theorem tentFactor_cast (k : ℕ) (s : ℝ) :
    (relativeTentFactor k s : ℂ) = 𝓕 (fun x => (scaledTent ((4:ℝ)^k) x : ℂ)) s := by
  rw [fourier_scaledTent (by positivity)]
  unfold relativeTentFactor
  push_cast
  rfl

private theorem tentFactor_le (k : ℕ) (s : ℝ) : |relativeTentFactor k s| ≤ 1 := by
  rw [← Real.norm_eq_abs, ← Complex.norm_real, tentFactor_cast]
  exact norm_fourier_scaledTent_le_one (by positivity) s

private theorem tentFactor_decay (k : ℕ) {s : ℝ} (hs : s ≠ 0) :
    |relativeTentFactor k s| ≤ ((4:ℝ)^k/|s|)^2 := by
  rw [← Real.norm_eq_abs, ← Complex.norm_real, tentFactor_cast]
  refine ((norm_fourier_scaledTent_le (T := (4:ℝ)^k) (by positivity) hs).trans (min_le_right _ _)).trans ?_
  exact pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_left (by positivity) (abs_pos.mpr hs)
      (le_mul_of_one_le_left (abs_nonneg _) (by linarith [Real.two_le_pi]))) 2

private theorem stepFactor_le (k : ℕ) (s : ℝ) : |digitStepFactor k s| ≤ 1 := by
  simpa only [Complex.norm_real,Real.norm_eq_abs] using norm_digitStepFactor_le_one k s

private theorem stepDerivative_sharp (k : ℕ) (x : ℝ) :
    let c := 3*Real.pi/(4:ℝ)^(k+1)
    ∃ d : ℝ, HasDerivAt (digitStepFactor k) d x ∧ |d| ≤ 2*c ∧ |d| ≤ 2*c^2*|x| := by
  intro c
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have he : digitStepFactor k = fun y => Real.cos (c*y)^2 := by
    funext y
    unfold digitStepFactor
    congr 2
    dsimp [c]
    ring
  have h := ((Real.hasDerivAt_cos (c*x)).comp x ((hasDerivAt_id x).const_mul c)).pow 2
  rw [he]
  refine ⟨_,h,?_⟩
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, Function.comp_apply, mul_one,
    abs_mul, abs_neg, abs_of_nonneg hc, abs_of_pos (by norm_num : (0:ℝ)<2)]
  have hcos := Real.abs_cos_le_one (c*x)
  have hsin := Real.abs_sin_le_one (c*x)
  have hp := mul_le_mul hcos hsin (abs_nonneg _) zero_le_one
  have ha : |Real.sin (c*x)| ≤ c*|x| := by simpa only [abs_mul,abs_of_nonneg hc] using
    (Real.abs_sin_le_abs (x := c*x))
  have hp' := mul_le_mul hcos ha (abs_nonneg _) zero_le_one
  constructor <;> linarith only [mul_le_mul_of_nonneg_right hp hc, mul_le_mul_of_nonneg_right hp' hc]

/-- The angular derivative costs a single frequency at high frequencies.
At low frequencies the vanishing derivative of the new digit multiplier
retains the full quadratic zero. -/
theorem relativeMultiplier_derivative (k : ℕ) {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) (s : ℝ) :
    ∃ d : ℝ, HasDerivAt (fun y => relativeMultiplier k y s) d z ∧
      |d| ≤ (100*Real.pi^2) * max 1 |s| *
        min ((|s|/(4:ℝ)^k)^2) (((4:ℝ)^k/|s|)^2) := by
  let c := 3*Real.pi/(4:ℝ)^(k+1)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  obtain ⟨a,ha,ha₁,ha₂⟩ := stepDerivative_sharp k ((1-z)*s)
  obtain ⟨b,hb,hb₁,hb₂⟩ := stepDerivative_sharp k (z*s)
  have ha' := ha.comp z (((hasDerivAt_id z).const_sub 1).mul_const s)
  have hb' := hb.comp z ((hasDerivAt_id z).mul_const s)
  have hd := ((ha'.fun_mul hb').const_mul (relativeTentFactor (k+1) s)).sub_const (relativeTentFactor k s)
  let A := digitStepFactor k ((1-z)*s)
  let B := digitStepFactor k (z*s)
  let t := relativeTentFactor (k+1) s
  have hnorm : |a*(-s)*B + A*(b*s)| ≤ (|a|+|b|)*|s| := by
    refine (abs_add_le _ _).trans ?_
    simp only [abs_mul,abs_neg]
    have h₁ := mul_le_mul_of_nonneg_left (stepFactor_le k (z*s)) (mul_nonneg (abs_nonneg a) (abs_nonneg s))
    have h₂ := mul_le_mul_of_nonneg_right (stepFactor_le k ((1-z)*s)) (mul_nonneg (abs_nonneg b) (abs_nonneg s))
    dsimp only [A,B]
    linarith only [h₁,h₂]
  have he : HasDerivAt (fun y => relativeMultiplier k y s) (t*(a*(-s)*B+A*(b*s))) z := by
    simpa only [one_mul,neg_one_mul, Function.comp_apply,id_eq,relativeMultiplier,t,A,B] using hd
  refine ⟨_,he,?_⟩
  rw [abs_mul]
  have henv : 1 ≤ max 1 |s| := le_max_left _ _
  have henv' : |s| ≤ max 1 |s| := le_max_right _ _
  have hfac : 0 ≤ 100*Real.pi^2 * max 1 |s| := by positivity
  rw [mul_min_of_nonneg _ _ hfac]
  refine le_min ?_ ?_
  · have hx : |(1-z)*s| ≤ |s| := by
      rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hz.2)]
      exact mul_le_of_le_one_left (abs_nonneg _) (by linarith [hz.1])
    have hy : |z*s| ≤ |s| := by
      rw [abs_mul,abs_of_nonneg hz.1]
      exact mul_le_of_le_one_left (abs_nonneg _) hz.2
    have hco : (|a|+|b|) ≤ 4*c^2*|s| := by
      have h₁ := ha₂.trans (mul_le_mul_of_nonneg_left hx (by positivity))
      have h₂ := hb₂.trans (mul_le_mul_of_nonneg_left hy (by positivity))
      change |a| ≤ 2*c^2*|s| at h₁
      change |b| ≤ 2*c^2*|s| at h₂
      linarith only [h₁,h₂]
    have heq : 4*c^2*|s| * |s| = (9/4)*Real.pi^2*(|s|/(4:ℝ)^k)^2 := by
      dsimp only [c]
      rw [pow_succ]
      field_simp
      ring
    calc
      _ ≤ |a*(-s)*B + A*(b*s)| := mul_le_of_le_one_left (abs_nonneg _) (tentFactor_le _ _)
      _ ≤ _ := hnorm
      _ ≤ _ := mul_le_mul_of_nonneg_right hco (abs_nonneg _)
      _ = _ := heq
      _ ≤ _ := by
        have hp := mul_le_mul_of_nonneg_right henv (show 0 ≤ Real.pi^2*(|s|/(4:ℝ)^k)^2 by positivity)
        have hq : 0 ≤ Real.pi^2*(|s|/(4:ℝ)^k)^2 := by positivity
        linarith only [hp,hq]
  · by_cases hs : s = 0
    · simp [hs]
    have hT : (1:ℝ) ≤ 4^k := one_le_pow₀ (by norm_num)
    have hcle : c ≤ 3*Real.pi := (div_le_self (by positivity) (one_le_pow₀ (by norm_num)))
    have hco : |a|+|b| ≤ 12*Real.pi := by
      change |a| ≤ 2*c at ha₁
      change |b| ≤ 2*c at hb₁
      linarith only [ha₁,hb₁,hcle]
    have hte : |t| ≤ 16*((4:ℝ)^k/|s|)^2 := by
      have h := tentFactor_decay (k+1) hs
      rw [pow_succ' (4:ℝ) k,mul_div_assoc,mul_pow] at h
      linarith only [h]
    have hsum := hnorm.trans (mul_le_mul_of_nonneg_right hco (abs_nonneg _))
    have hbig : 192*Real.pi ≤ 100*Real.pi^2 := by
      nlinarith only [mul_le_mul_of_nonneg_left Real.two_le_pi Real.pi_pos.le]
    have hlast := mul_le_mul_of_nonneg_right (mul_le_mul hbig henv' (abs_nonneg _) (by positivity))
      (sq_nonneg ((4:ℝ)^k/|s|))
    linarith only [mul_le_mul hte hsum (abs_nonneg _) (by positivity),hlast]

private theorem tentFactor_sub_one (k : ℕ) (s : ℝ) :
    |1-relativeTentFactor k s| ≤ Real.pi^2*(s/(4:ℝ)^k)^2 := by
  have h := norm_one_sub_fourier_scaledTent_le (T := (4:ℝ)^k) (by positivity) s
  rwa [← tentFactor_cast, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h

private theorem stepFactor_sub_one (k : ℕ) (s : ℝ) :
    |digitStepFactor k s-1| ≤ (3*Real.pi)^2*(s/(4:ℝ)^(k+1))^2 := by
  simpa only [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using
    norm_digitStepFactor_sub_one_le k s

theorem relativeMultiplier_bound (k : ℕ) {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) (s : ℝ) :
    |relativeMultiplier k z s| ≤ 100*Real.pi^2 *
      min ((|s|/(4:ℝ)^k)^2) (((4:ℝ)^k/|s|)^2) := by
  let X := digitStepFactor k ((1-z)*s)
  let Y := digitStepFactor k (z*s)
  let a := relativeTentFactor (k+1) s
  let b := relativeTentFactor k s
  have h₁ : |X| ≤ 1 := stepFactor_le _ _
  have h₂ : |Y| ≤ 1 := stepFactor_le _ _
  have ha : |a| ≤ 1 := tentFactor_le _ _
  have hb : |b| ≤ 1 := tentFactor_le _ _
  change |a*(X*Y)-b| ≤ _
  rw [mul_min_of_nonneg _ _ (by positivity : 0 ≤ 100*Real.pi^2)]
  refine le_min ?_ ?_
  · let S := (|s|/(4:ℝ)^k)^2
    have hs := sq_nonneg (|s|/(4:ℝ)^k)
    have hred (v : ℝ) (hv : |v| ≤ 1) : ((v*s)/(4:ℝ)^(k+1))^2 ≤ S := by
      have ht : (v*s)/(4:ℝ)^(k+1) = (v/4)*(s/(4:ℝ)^k) := by rw [pow_succ]; ring
      have hv' := pow_le_pow_left₀ (abs_nonneg _) hv 2
      rw [sq_abs,one_pow] at hv'
      rw [ht,mul_pow,div_pow]
      dsimp [S]
      rw [show (|s|/(4:ℝ)^k)^2 = (s/(4:ℝ)^k)^2 by simp only [div_pow,sq_abs]]
      exact mul_le_of_le_one_left (sq_nonneg _) (by linarith)
    have hbnd (v : ℝ) (hv : |v| ≤ 1) := (stepFactor_sub_one k (v*s)).trans
      (mul_le_mul_of_nonneg_left (hred v hv) (sq_nonneg _))
    have hX : |X-1| ≤ (3*Real.pi)^2*S := hbnd _ (by rw [abs_of_nonneg (sub_nonneg.mpr hz.2)]; linarith [hz.1])
    have hY : |Y-1| ≤ (3*Real.pi)^2*S := hbnd _ (by rw [abs_of_nonneg hz.1]; exact hz.2)
    have hA : |a-1| ≤ Real.pi^2*S := by
      rw [abs_sub_comm]
      exact (tentFactor_sub_one (k+1) s).trans (mul_le_mul_of_nonneg_left
        (by simpa using hred 1 (by norm_num)) (sq_nonneg _))
    have hB : |1-b| ≤ Real.pi^2*S := by
      simpa only [S, div_pow, sq_abs] using tentFactor_sub_one k s
    have hXY : |X*Y-1| ≤ |X-1|+|Y-1| := by
      rw [show X*Y-1 = (X-1)+X*(Y-1) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul]
      exact add_le_add le_rfl (mul_le_of_le_one_left (abs_nonneg _) h₁)
    have hsum : |a*(X*Y)-b| ≤ (|a-1|+|X*Y-1|)+|1-b| := by
      rw [show a*(X*Y)-b = ((a-1)+a*(X*Y-1))+(1-b) by ring]
      refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul]
      exact add_le_add le_rfl (mul_le_of_le_one_left (abs_nonneg _) ha)
    change _ ≤ 100*Real.pi^2*S
    have hpos : 0 ≤ Real.pi^2*S := by dsimp [S]; positivity
    linarith only [hsum,hXY,hX,hY,hA,hB,hpos]
  · by_cases hs : s = 0
    · simp [hs,a,b,X,Y,relativeTentFactor,digitStepFactor]
    have hxy : |X*Y| ≤ 1 := by simpa [abs_mul] using mul_le_mul h₁ h₂ (abs_nonneg _) zero_le_one
    have hA := tentFactor_decay (k+1) hs
    have hB := tentFactor_decay k hs
    rw [pow_succ' (4:ℝ) k,mul_div_assoc,mul_pow] at hA
    have hsum := abs_sub (a*(X*Y)) b
    rw [abs_mul] at hsum
    have hcoeff : 17 ≤ 100*Real.pi^2 := by nlinarith [Real.two_le_pi,sq_nonneg (Real.pi-2)]
    linarith only [hsum,mul_le_of_le_one_right (abs_nonneg a) hxy,hA,hB,
      mul_le_mul_of_nonneg_right hcoeff (sq_nonneg ((4:ℝ)^k/|s|))]

end Favard
