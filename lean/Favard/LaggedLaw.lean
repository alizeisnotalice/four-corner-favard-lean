import Favard.KernelDigits

/-! The finite independent digit reindexing on the first gap. -/

noncomputable section
open Finset
namespace Favard

/-- The signed digit of two independent fair binary labels. -/
def laggedDigit (d : DifferenceDigit) : ℝ := differenceDigit d / 3

/-- The expectation for \(\pi(-1)=\pi(1)=1/4,\ \pi(0)=1/2\). -/
def laggedDigitAverage (f : ℝ → ℝ) : ℝ :=
  (1/4) * ∑ d : DifferenceDigit, f (laggedDigit d)

theorem laggedDigitAverage_eq (f : ℝ → ℝ) :
    laggedDigitAverage f = (f (-1) + 2*f 0 + f 1)/4 := by
  unfold laggedDigitAverage
  have hs := Fintype.sum_prod_type'
    (f := fun (a b : Fin 2) => f (laggedDigit (a,b)))
  simp only [Prod.eta] at hs
  rw [hs]
  norm_num [Fin.sum_univ_succ, laggedDigit, differenceDigit]
  ring

theorem laggedDigitAverage_mono {f g : ℝ → ℝ} (h : f ≤ g) :
    laggedDigitAverage f ≤ laggedDigitAverage g :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ => h _) (by norm_num)

theorem laggedDigitAverage_const (a : ℝ) : laggedDigitAverage (fun _ => a) = a := by
  rw [laggedDigitAverage_eq]
  ring

theorem laggedDigitAverage_mul (a : ℝ) (f : ℝ → ℝ) :
    laggedDigitAverage (fun x => a*f x) = a*laggedDigitAverage f := by
  rw [laggedDigitAverage_eq, laggedDigitAverage_eq]
  ring

private theorem laggedDigitAverage_comm (f : ℝ → ℝ → ℝ) :
    (laggedDigitAverage fun i => laggedDigitAverage fun j => f i j) =
      laggedDigitAverage fun j => laggedDigitAverage fun i => f i j := by
  simp only [laggedDigitAverage, ← Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]

/-- One pair of independent signed digits. The first coordinate is the delayed string. -/
def laggedStep (U V : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  laggedDigitAverage fun j => laggedDigitAverage fun i => f (4*x+U*j+V*i)

theorem laggedStep_mono (U V : ℝ) : Monotone (laggedStep U V) :=
  fun _ _ h _ => laggedDigitAverage_mono fun _ => laggedDigitAverage_mono fun _ => h _

theorem laggedStep_const_mul (U V a : ℝ) (f : ℝ → ℝ) :
    laggedStep U V (fun x => a * f x) = fun x => a * laggedStep U V f x := by
  funext x
  unfold laggedStep
  simp_rw [laggedDigitAverage_mul]

/-- The independent unpaired digit at the last step. -/
def laggedClose (V : ℝ) (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  laggedDigitAverage fun i => f (4*y+V*i)

private theorem laggedStep_head (U V : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    laggedStep (4*U) V f x =
      laggedDigitAverage fun j => laggedClose V f (x+U*j) := by
  simp only [laggedStep, laggedClose, mul_add, mul_assoc]

/-- Moving the unpaired digit through one averaged transition is a permutation
of three independent finite signed digits. -/
theorem laggedClose_step (U V : ℝ) (f : ℝ → ℝ) :
    laggedClose V (laggedStep (4*U) V f) = laggedStep U V (laggedClose V f) := by
  funext y
  simp only [laggedClose, laggedStep]
  rw [laggedDigitAverage_comm]
  congr 1
  funext j
  congr 1
  funext i
  congr 1
  funext b
  congr 1
  ring

theorem laggedClose_iterate (n : ℕ) (U V : ℝ) (f : ℝ → ℝ) :
    laggedClose V (((laggedStep (4*U) V)^[n]) f) =
      ((laggedStep U V)^[n]) (laggedClose V f) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', laggedClose_step, ih, Function.iterate_succ_apply']

private theorem laggedStep_eq_transfer (u : ℝ) (f : ℝ → ℝ) :
    laggedStep (3-u) u f = fun x => (1/16) * transfer u f x := by
  funext x
  rw [transfer_eq_nine]
  unfold laggedStep
  rw [laggedDigitAverage_eq]
  simp_rw [laggedDigitAverage_eq]
  simp only [mul_neg, mul_one, mul_zero, add_zero, sub_eq_add_neg]
  ring_nf

private theorem laggedStep_iterate_eq_transfer (n : ℕ) (u : ℝ) (f : ℝ → ℝ) :
    ((laggedStep (3-u) u)^[n]) f = fun x => (1/16:ℝ)^n * ((transfer u)^[n]) f x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, laggedStep_const_mul, laggedStep_eq_transfer]
    funext x
    rw [Function.iterate_succ_apply', pow_succ, mul_assoc]

private theorem laggedStep_iterate_rescale (n : ℕ) (a U V : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    ((laggedStep U V)^[n]) (fun y => f (a*y)) x =
      ((laggedStep (a*U) (a*V))^[n]) f (a*x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    simp only [laggedStep]
    simp_rw [ih]
    congr 1
    funext j
    congr 1
    funext i
    ring_nf

/-- The manuscript's transformed parameter \(U'=3/(1+4t)\). -/
def laggedU (t : ℝ) : ℝ := 3/(1+4*t)

/-- The exact averaging functional for the lagged chain. -/
def laggedAverage (n : ℕ) (U : ℝ) (g : ℝ → ℝ) : ℝ :=
  laggedDigitAverage fun j => ((laggedStep U (3-U))^[n]) g ((5+j)*U-3)

/-- The lagged chain with terminal triangle, scaled by \(4^n/4\). -/
def laggedRate (n : ℕ) (U : ℝ) : ℝ := (4:ℝ)^n/4 * laggedAverage n U tent

/-- Averaging the last factor against the unpaired digit gives the terminal
function \(\Phi\), with the two spatial coordinate systems rescaled. -/
def laggedTerminal (U : ℝ) : ℝ → ℝ :=
  laggedClose (3-U) fun x => tent (x/(1+U))

theorem laggedAverage_mono (n : ℕ) (U : ℝ) {f g : ℝ → ℝ} (h : f ≤ g) :
    laggedAverage n U f ≤ laggedAverage n U g :=
  laggedDigitAverage_mono fun _ => ((laggedStep_mono U (3-U)).iterate n) h _

theorem laggedAverage_const_mul (n : ℕ) (U a : ℝ) (f : ℝ → ℝ) :
    laggedAverage n U (fun x => a*f x) = a*laggedAverage n U f := by
  have he : ∀ n : ℕ, ((laggedStep U (3-U))^[n]) (fun x => a*f x) =
      fun x => a*((laggedStep U (3-U))^[n]) f x := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, laggedStep_const_mul, Function.iterate_succ_apply']
  unfold laggedAverage
  simp_rw [he]
  exact laggedDigitAverage_mul a _

private theorem energyIncrement_eq_independent (n : ℕ) {t : ℝ} (h₁ : 1/2 ≤ t) (h₂ : t ≤ 1) :
    energyIncrement n t = (4:ℝ)^n/4 *
      ((laggedStep (3-normShift t) (normShift t))^[n]) tent (3-normShift t-normShift t) := by
  rw [energyIncrement_eq_transfer n h₁ h₂, laggedStep_iterate_eq_transfer, pow_succ]
  have he : (4:ℝ)^n*(1/16:ℝ)^n = (1/4:ℝ)^n := by rw [← mul_pow]; norm_num
  rw [show (4:ℝ)^n/4 * ((1/16:ℝ)^n * ((transfer (normShift t))^[n]) tent
      (3 - normShift t - normShift t)) =
    (4:ℝ)^n*(1/16:ℝ)^n * (1/4) * ((transfer (normShift t))^[n]) tent
      (3 - normShift t - normShift t) by ring, he]

/-- Exact equality with the original finite energy increment on the slope band.
The initial and final digits are independent of all delayed pairs. -/
theorem energyIncrement_eq_laggedAverage (n : ℕ) {t : ℝ} (h₁ : 1/2 ≤ t) (h₂ : t ≤ 1) :
    energyIncrement (n+1) t = (4:ℝ)^n * laggedAverage n (laggedU t) (laggedTerminal (laggedU t)) := by
  let u := normShift t
  let U := laggedU t
  let A := 1+U
  have hd : 0 < 1+t := by linarith
  have hd' : 0 < 1+4*t := by linarith
  have hA : A ≠ 0 := (show 0 < A by dsimp [A,U,laggedU]; positivity).ne'
  have hu : A*(3-u) = 4*U := by
    dsimp [A,U,u,laggedU,normShift]
    field_simp [hd.ne',hd'.ne']
    ring
  have hv : A*u = 3-U := by
    dsimp [A,U,u,laggedU,normShift]
    field_simp [hd.ne',hd'.ne']
    ring
  have hstart : A*(3-u-u) = 5*U-3 := by
    dsimp only [A] at hu hv ⊢
    linarith only [hu,hv]
  have hh : tent = (fun y => tent ((A*y)/A)) := by
    funext y
    rw [mul_comm A y, mul_div_cancel_right₀ _ hA]
  have hs := laggedStep_iterate_rescale (n+1) A (3-u) u (fun y => tent (y/A)) (3-u-u)
  rw [← hh, hu, hv, hstart] at hs
  rw [energyIncrement_eq_independent (n+1) h₁ h₂, pow_succ]
  change (4:ℝ)^n*4/4 * ((laggedStep (3-u) u)^[n+1]) tent (3-u-u) = _
  rw [hs, Function.iterate_succ_apply', laggedStep_head, laggedClose_iterate]
  rw [show (4:ℝ)^n*4/4 = (4:ℝ)^n by ring]
  apply congrArg (fun a : ℝ => (4:ℝ)^n*a)
  change
    (laggedDigitAverage fun j => ((laggedStep U (3-U))^[n])
      (laggedClose (3-U) (fun y => tent (y/A))) (5*U-3+U*j)) =
    (laggedDigitAverage fun j => ((laggedStep U (3-U))^[n])
      (laggedClose (3-U) (fun y => tent (y/A))) ((5+j)*U-3))
  refine congrArg laggedDigitAverage (funext ?_)
  intro j
  rw [show 5*U-3+U*j = (5+j)*U-3 by ring]

end Favard
