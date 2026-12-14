import Favard.CorrelatedPlanarFourier

/-! Pointwise truncation for the correlated transform and both coordinate
derivatives. Only the mass-one conditions of the individual laws enter. -/
noncomputable section
open Complex Finset MeasureTheory
namespace Favard.CorrelatedPlanar

set_option maxHeartbeats 1200000

def invScale (n : ℕ) : ℝ := (4:ℝ)⁻¹^n

theorem invScale_le_one (n : ℕ) : invScale n ≤ 1 := by
  unfold invScale
  exact pow_le_one₀ (by norm_num) (by norm_num)

theorem invScale_succ (n : ℕ) : invScale (n+1) = invScale n/4 := by
  simp [invScale,pow_succ,div_eq_mul_inv]

private theorem center_snoc (axis : Bool) (n : ℕ) (w : Word n) (d : Digit) :
    center axis (n+1) ((snocEquiv n).symm (w,d)) =
      center axis n w + invScale n*digitPosition axis d := by
  rcases w with ⟨u,v⟩
  rcases d with ⟨i,j⟩
  cases axis
  · change diffPrefixCenter (n+1) (u,i) = diffPrefixCenter n u + invScale n*digitPosition false (i,j)
    rw [diffPrefixCenter_succ]
    simp only [digitPosition, Bool.false_eq_true, ite_false, invScale, pow_succ]
    ring
  · change diffPrefixCenter (n+1) (v,j) = diffPrefixCenter n v + invScale n*digitPosition true (i,j)
    rw [diffPrefixCenter_succ]
    simp only [digitPosition, ite_true, invScale, pow_succ]
    ring

private theorem phaseRate_add (a b : ℝ) : phaseRate (a+b) = phaseRate a + phaseRate b := by
  unfold phaseRate
  push_cast
  ring

private theorem phaseRate_mul (a b : ℝ) : phaseRate (a*b) = (a:ℂ)*phaseRate b := by
  unfold phaseRate
  push_cast
  ring

private theorem atom_mul (a b x : ℝ) : fourierAtom (a*b) x = fourierAtom b (a*x) := by
  unfold fourierAtom phaseRate
  push_cast
  congr 1
  ring

private def letterSum (v : Digit → ℂ) (x y : ℝ) : ℂ :=
  ∑ d, v d * fourierAtom (digitPosition false d) x * fourierAtom (digitPosition true d) y

def letterGradient (axis : Bool) (p : Digit → ℝ) (x y : ℝ) : ℂ :=
  letterSum (fun d => (p d : ℂ)*phaseRate (digitPosition axis d)) x y

private theorem Fourier_snoc_product (n : ℕ) (v : Word n → ℂ) (w : Digit → ℂ) (x y : ℝ) :
    Fourier (n+1) (fun u => v (snocEquiv n u).1 * w (snocEquiv n u).2) x y =
      Fourier n v x y * letterSum w (invScale n*x) (invScale n*y) := by
  unfold Fourier letterSum
  rw [Fintype.sum_equiv (snocEquiv n)
    (fun u => v (snocEquiv n u).1 * w (snocEquiv n u).2 * fourierAtom (center false (n+1) u) x *
      fourierAtom (center true (n+1) u) y)
    (fun u : Word n × Digit => v u.1 * w u.2 *
      fourierAtom (center false (n+1) ((snocEquiv n).symm u)) x *
      fourierAtom (center true (n+1) ((snocEquiv n).symm u)) y)]
  · rw [Fintype.sum_prod_type,sum_mul]
    refine sum_congr rfl fun u _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun d _ => ?_
    rw [center_snoc,center_snoc,fourierAtom_add,fourierAtom_add,atom_mul,atom_mul]
    ring
  · intro u
    simp

private theorem Fourier_add (n : ℕ) (u v : Word n → ℂ) (x y : ℝ) :
    Fourier n (fun w => u w+v w) x y = Fourier n u x y + Fourier n v x y := by
  simp only [Fourier,add_mul,sum_add_distrib]

private theorem Fourier_const_mul (n : ℕ) (a : ℂ) (u : Word n → ℂ) (x y : ℝ) :
    Fourier n (fun w => a*u w) x y = a*Fourier n u x y := by
  simp only [Fourier,mul_sum,mul_assoc]

theorem transform_succ (p : Law) (n : ℕ) (x y : ℝ) :
    transform p (n+1) x y = transform p n x y * letter (p n) (invScale n*x) (invScale n*y) := by
  unfold transform
  have hv (w : Word (n+1)) : (wordWeight p (n+1) w : ℂ) =
      (wordWeight p n (snocEquiv n w).1 : ℂ)*(p n (snocEquiv n w).2 : ℂ) := by
    rcases w with ⟨⟨u,i⟩,⟨v,j⟩⟩
    exact Complex.ofReal_mul (wordWeight p n (u,v)) (p n (i,j))
  rw [funext hv]
  exact Fourier_snoc_product n (fun w => wordWeight p n w) (fun d => p n d) x y

theorem gradient_succ (axis : Bool) (p : Law) (n : ℕ) (x y : ℝ) :
    gradient axis p (n+1) x y =
      gradient axis p n x y * letter (p n) (invScale n*x) (invScale n*y) +
        (invScale n:ℂ) * (transform p n x y * letterGradient axis (p n) (invScale n*x) (invScale n*y)) := by
  have hv (w : Word (n+1)) : (wordWeight p (n+1) w : ℂ)*phaseRate (center axis (n+1) w) =
      ((wordWeight p n (snocEquiv n w).1 : ℂ)*phaseRate (center axis n (snocEquiv n w).1)) *
        (p n (snocEquiv n w).2 : ℂ) +
      (invScale n:ℂ)*((wordWeight p n (snocEquiv n w).1 : ℂ)*
        ((p n (snocEquiv n w).2 : ℂ)*phaseRate (digitPosition axis (snocEquiv n w).2))) := by
    have hw := center_snoc axis n (snocEquiv n w).1 (snocEquiv n w).2
    rw [show ((snocEquiv n).symm ((snocEquiv n w).1,(snocEquiv n w).2)) = w by simp] at hw
    rw [hw, phaseRate_add, phaseRate_mul]
    rcases w with ⟨⟨u,i⟩,⟨v,j⟩⟩
    change ((wordWeight p n (u,v)*p n (i,j):ℝ):ℂ) *
        (phaseRate (center axis n (u,v))+(invScale n:ℂ)*phaseRate (digitPosition axis (i,j))) = _
    rw [Complex.ofReal_mul]
    change _ = ((wordWeight p n (u,v):ℂ)*phaseRate (center axis n (u,v)))*(p n (i,j):ℂ) +
      (invScale n:ℂ)*((wordWeight p n (u,v):ℂ)*((p n (i,j):ℂ)*phaseRate (digitPosition axis (i,j))))
    ring
  unfold gradient transform letterGradient
  rw [funext hv,Fourier_add,Fourier_const_mul,
    Fourier_snoc_product n (fun w => (wordWeight p n w:ℂ)*phaseRate (center axis n w))
      (fun d => (p n d:ℂ)) x y,
    Fourier_snoc_product n (fun w => (wordWeight p n w:ℂ))
      (fun d => (p n d:ℂ)*phaseRate (digitPosition axis d)) x y]
  rfl

theorem norm_phaseRate (a : ℝ) : ‖phaseRate a‖ = (2*Real.pi)*|a| := by
  simp [phaseRate, abs_of_nonneg Real.pi_pos.le, Real.norm_eq_abs]

theorem norm_letter_le {p : Digit → ℝ} (hp : ∀ d, 0 ≤ p d) (hs : ∑ d, p d = 1) (x y : ℝ) :
    ‖letter p x y‖ ≤ 1 := by
  unfold letter
  refine (norm_sum_le _ _).trans_eq ?_
  simp only [norm_mul,norm_fourierAtom,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hp _),hs]

theorem norm_letterGradient_le {p : Digit → ℝ} (hp : ∀ d, 0 ≤ p d) (hs : ∑ d, p d = 1)
    (axis : Bool) (x y : ℝ) : ‖letterGradient axis p x y‖ ≤ (2*Real.pi)*(3/4) := by
  unfold letterGradient letterSum
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul,norm_fourierAtom,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (hp _),norm_phaseRate]
  calc
    _ ≤ ∑ d, p d * ((2*Real.pi)*(3/4)) := by
      apply Finset.sum_le_sum
      intro d _
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (digitPosition_abs_le _ _) (by positivity)) (hp d)
    _ = _ := by rw [← sum_mul,hs,one_mul]

theorem transform_truncate {p : Law} (hp : Probability p) {j n : ℕ} (hjn : j ≤ n) (x y : ℝ) :
    ‖transform p n x y‖ ≤ ‖transform p j x y‖ := by
  apply (antitone_nat_of_succ_le (f:=fun n => ‖transform p n x y‖) ?_) hjn
  intro n
  rw [transform_succ,norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_letter_le (hp.1 n) (hp.2 n) _ _)

private theorem gradient_step {p : Law} (hp : Probability p) (axis : Bool) (n : ℕ) (x y : ℝ) :
    ‖gradient axis p (n+1) x y‖ ≤
      ‖gradient axis p n x y‖ + (2*Real.pi)*(3/4)*invScale n*‖transform p n x y‖ := by
  rw [gradient_succ]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (show 0 ≤ invScale n by unfold invScale; positivity)]
  have h₀ := mul_le_of_le_one_right (norm_nonneg (gradient axis p n x y))
    (norm_letter_le (hp.1 n) (hp.2 n) (invScale n*x) (invScale n*y))
  have h₁ := mul_le_mul_of_nonneg_left
    (norm_letterGradient_le (hp.1 n) (hp.2 n) axis (invScale n*x) (invScale n*y))
    (show 0 ≤ invScale n*‖transform p n x y‖ from mul_nonneg (by unfold invScale; positivity) (norm_nonneg _))
  linarith only [h₀,h₁]

theorem gradient_truncate {p : Law} (hp : Probability p) (axis : Bool) {j n : ℕ} (hjn : j ≤ n) (x y : ℝ) :
    ‖gradient axis p n x y‖ ≤ ‖gradient axis p j x y‖ + 2*Real.pi*‖transform p j x y‖ := by
  have hh (b : ℕ) : ‖gradient axis p (j+b) x y‖ ≤ ‖gradient axis p j x y‖ +
      (2*Real.pi)*(invScale j-invScale (j+b))*‖transform p j x y‖ := by
    induction b with
    | zero => simp
    | succ b ih =>
      have h₁ := gradient_step hp axis (j+b) x y
      have h₂ := mul_le_mul_of_nonneg_left (transform_truncate hp (Nat.le_add_right j b) x y)
        (show 0 ≤ (2*Real.pi)*(3/4)*invScale (j+b) by unfold invScale; positivity)
      rw [← Nat.add_assoc,invScale_succ]
      linarith only [h₁,h₂,ih]
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hjn
  refine (hh b).trans ?_
  have h := invScale_le_one j
  have h₀ : 0 ≤ invScale (j+b) := by unfold invScale; positivity
  have h₁ := mul_le_mul_of_nonneg_right (show invScale j-invScale (j+b) ≤ 1 by linarith only [h,h₀])
    (show 0 ≤ 2*Real.pi*‖transform p j x y‖ by positivity)
  linarith only [h₁]

theorem fourierAtom_hasDerivAt (a x : ℝ) :
    HasDerivAt (fourierAtom a) (fourierAtom a x * phaseRate a) x := by
  unfold fourierAtom
  simpa using! ((Complex.hasDerivAt_exp _).comp (x:ℂ)
    ((hasDerivAt_id (x:ℂ)).const_mul (phaseRate a))).comp_ofReal

theorem transform_hasDerivAt_first (p : Law) (n : ℕ) (x y : ℝ) :
    HasDerivAt (fun s => transform p n s y) (gradient false p n x y) x := by
  unfold transform gradient Fourier
  apply HasDerivAt.fun_sum
  intro w _
  convert (((fourierAtom_hasDerivAt (center false n w) x).const_mul (wordWeight p n w : ℂ)).mul_const
    (fourierAtom (center true n w) y)) using 1
  ring

theorem transform_hasDerivAt_second (p : Law) (n : ℕ) (x y : ℝ) :
    HasDerivAt (fun s => transform p n x s) (gradient true p n x y) y := by
  unfold transform gradient Fourier
  apply HasDerivAt.fun_sum
  intro w _
  convert (fourierAtom_hasDerivAt (center true n w) y).const_mul
    ((wordWeight p n w : ℂ)*fourierAtom (center false n w) x) using 1
  ring

end Favard.CorrelatedPlanar
