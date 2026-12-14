import Favard.PeriodBand
import Mathlib.MeasureTheory.Integral.Prod

/-! Period integrals for a pair of balanced digit strings. The digits at each
location may have a correlated law, with independence across locations. -/
noncomputable section
open MeasureTheory Complex Finset Set Filter
open scoped ComplexConjugate BigOperators
namespace Favard.CorrelatedPlanar

set_option maxHeartbeats 1200000

def planarTrigSum {α : Type*} [Fintype α] (T : ℝ) (q r : α → ℤ) (v : α → ℂ)
    (x y : ℝ) : ℂ :=
  ∑ i, v i * periodChar T (q i) x * periodChar T (r i) y

theorem continuous_planarTrigSum {α : Type*} [Fintype α] (T : ℝ) (q r : α → ℤ) (v : α → ℂ) :
    Continuous (Function.uncurry (planarTrigSum T q r v)) := by
  unfold Function.uncurry planarTrigSum
  exact continuous_finsetSum _ fun i _ => (continuous_const.mul
    ((continuous_periodChar T (q i)).comp continuous_fst)).mul
      ((continuous_periodChar T (r i)).comp continuous_snd)

/-- The two coordinate maps need only be injective jointly. -/
theorem planarTrigSum_period_l2 {α : Type*} [Fintype α] {T : ℝ} (hT : 0 < T)
    {q r : α → ℤ} (hinj : Function.Injective (fun i => (q i,r i))) (v : α → ℂ) :
    (∫ x in (0:ℝ)..T, ∫ y in (0:ℝ)..T, ‖planarTrigSum T q r v x y‖^2) =
      T^2 * ∑ i, ‖v i‖^2 := by
  classical
  have he (x y : ℝ) : ((‖planarTrigSum T q r v x y‖^2 : ℝ) : ℂ) =
      ∑ i, ∑ j, ((v i * conj (v j)) * periodChar T (q i-q j) x) * periodChar T (r i-r j) y := by
    rw [Complex.sq_norm, Complex.normSq_eq_conj_mul_self]
    simp only [planarTrigSum,map_sum,map_mul,sum_mul,mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [← char_product,← char_product]
    ring
  let A (i j : α) (x : ℝ) := (v i * conj (v j)) * periodChar T (q i-q j) x
  let B (i j : α) := if r i-r j = 0 then (T:ℂ) else 0
  have hc (i j : α) : Continuous (A i j) := continuous_const.mul (continuous_periodChar _ _)
  have hy (x : ℝ) (i j : α) :
      Continuous (fun y => A i j x * periodChar T (r i-r j) y) :=
    continuous_const.mul (continuous_periodChar _ _)
  have hInner (x : ℝ) : (((∫ y in (0:ℝ)..T, ‖planarTrigSum T q r v x y‖^2) : ℝ) : ℂ) =
      ∑ i, ∑ j, A i j x * B i j := by
    rw [intervalIntegral.integral_of_le hT.le, ← integral_complex_ofReal]
    simp_rw [he]
    rw [← intervalIntegral.integral_of_le hT.le,
      intervalIntegral.integral_finsetSum (s:=univ) (fun i _ =>
        (continuous_finsetSum univ (fun j _ => hy x i j)).intervalIntegrable 0 T)]
    simp_rw [intervalIntegral.integral_finsetSum (s:=univ) (fun j _ => (hy x _ j).intervalIntegrable 0 T),
      intervalIntegral.integral_const_mul,integral_periodChar hT]
    rfl
  apply Complex.ofReal_injective
  rw [intervalIntegral.integral_of_le hT.le, ← integral_complex_ofReal]
  simp_rw [hInner]
  have hOuter (i : α) : (∫ x in (0:ℝ)..T, ∑ j, A i j x * B i j) =
      ∑ j, (∫ x in (0:ℝ)..T, A i j x) * B i j := by
    rw [intervalIntegral.integral_finsetSum (s:=univ) (f:=fun j x => A i j x * B i j)
      (fun j _ => ((hc i j).mul continuous_const).intervalIntegrable 0 T)]
    simp_rw [intervalIntegral.integral_mul_const]
  rw [← intervalIntegral.integral_of_le hT.le,
    intervalIntegral.integral_finsetSum (s:=univ) (f:=fun i x => ∑ j, A i j x * B i j) (fun i _ =>
      (continuous_finsetSum univ (fun j _ => (hc i j).mul continuous_const)).intervalIntegrable 0 T)]
  simp_rw [hOuter]
  unfold A
  simp_rw [intervalIntegral.integral_const_mul,integral_periodChar hT]
  push_cast
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · simp only [sub_self,ite_true,B]
    have hnorm : (‖v i‖:ℂ)^2 = conj (v i)*v i := by
      rw [← Complex.ofReal_pow ‖v i‖ 2,Complex.sq_norm,Complex.normSq_eq_conj_mul_self]
    rw [hnorm]
    ring
  · intro j _ hji
    by_cases hq : q i = q j
    · have hr : r i ≠ r j := fun h => hji (hinj (Prod.ext hq h)).symm
      simp [B,hr,sub_eq_zero]
    · simp [hq,sub_eq_zero]
  · simp

abbrev Digit := Fin 3 × Fin 3
abbrev Word (n : ℕ) := DiffWord n × DiffWord n
abbrev Law := ℕ → Digit → ℝ

def Probability (p : Law) : Prop :=
  (∀ n d, 0 ≤ p n d) ∧ ∀ n, ∑ d, p n d = 1

def wordWeight (p : Law) : (n : ℕ) → Word n → ℝ
  | 0, _ => 1
  | n+1, ((u,i),(v,j)) => wordWeight p n (u,v) * p n (i,j)

def snocEquiv (n : ℕ) : Word (n+1) ≃ Word n × Digit :=
  Equiv.prodProdProdComm (DiffWord n) (Fin 3) (DiffWord n) (Fin 3)

def collision (p : Law) (n : ℕ) : ℝ :=
  ∏ j ∈ Finset.range n, ∑ d, (p j d)^2

theorem wordWeight_nonneg {p : Law} (hp : Probability p) (n : ℕ) (w : Word n) :
    0 ≤ wordWeight p n w := by
  induction n with
  | zero => exact zero_le_one
  | succ n ih =>
    rcases w with ⟨⟨u,i⟩,⟨v,j⟩⟩
    exact mul_nonneg (ih (u,v)) (hp.1 n (i,j))

theorem wordWeight_sum {p : Law} (hp : Probability p) (n : ℕ) :
    ∑ w : Word n, wordWeight p n w = 1 := by
  induction n with
  | zero => change (∑ _ : Unit × Unit, (1:ℝ)) = 1; simp
  | succ n ih =>
    rw [Fintype.sum_equiv (snocEquiv n) _ (fun w : Word n × Digit => wordWeight p n w.1 * p n w.2)]
    · rw [Fintype.sum_prod_type]
      simp_rw [← mul_sum, hp.2, mul_one]
      exact ih
    · intro w
      rcases w with ⟨⟨u,i⟩,⟨v,j⟩⟩
      rfl

theorem wordWeight_sq_sum (p : Law) (n : ℕ) :
    ∑ w : Word n, (wordWeight p n w)^2 = collision p n := by
  induction n with
  | zero => change (∑ _ : Unit × Unit, (1:ℝ)^2) = _; simp [collision]
  | succ n ih =>
    rw [Fintype.sum_equiv (snocEquiv n) _ (fun w : Word n × Digit => (wordWeight p n w.1 * p n w.2)^2)]
    · rw [Fintype.sum_prod_type]
      simp_rw [mul_pow,← mul_sum]
      rw [← sum_mul,ih]
      unfold collision
      rw [Finset.prod_range_succ]
    · intro w
      rcases w with ⟨⟨u,i⟩,⟨v,j⟩⟩
      rfl

def center (axis : Bool) (n : ℕ) (w : Word n) : ℝ :=
  if axis then diffPrefixCenter n w.2 else diffPrefixCenter n w.1

def digitPosition (axis : Bool) (d : Digit) : ℝ :=
  3*((if axis then d.2.val else d.1.val : ℕ) - (1:ℝ))/4

theorem center_abs_le (axis : Bool) (n : ℕ) (w : Word n) : |center axis n w| ≤ 1 := by
  cases axis <;> exact (abs_diffPrefixCenter_le _ _).trans (sub_le_self _ (by positivity))

theorem digitPosition_abs_le (axis : Bool) (d : Digit) : |digitPosition axis d| ≤ 3/4 := by
  rcases d with ⟨i,j⟩
  cases axis <;> fin_cases i <;> fin_cases j <;> norm_num [digitPosition]

def Fourier (n : ℕ) (v : Word n → ℂ) (x y : ℝ) : ℂ :=
  ∑ w, v w * fourierAtom (center false n w) x * fourierAtom (center true n w) y

def transform (p : Law) (n : ℕ) (x y : ℝ) : ℂ := Fourier n (fun w => wordWeight p n w) x y

def gradient (axis : Bool) (p : Law) (n : ℕ) (x y : ℝ) : ℂ :=
  Fourier n (fun w => (wordWeight p n w : ℂ) * phaseRate (center axis n w)) x y

def letter (p : Digit → ℝ) (x y : ℝ) : ℂ :=
  ∑ d, (p d : ℂ) * fourierAtom (digitPosition false d) x * fourierAtom (digitPosition true d) y

private theorem atom_center_eq_period (n : ℕ) (w : DiffWord n) (x : ℝ) :
    fourierAtom (diffPrefixCenter n w) x = periodChar ((4:ℝ)^n) (-3*diffPrefixCode n w) x := by
  unfold fourierAtom phaseRate periodChar charRate diffPrefixCenter
  apply congrArg Complex.exp
  push_cast
  rw [inv_pow]
  ring

theorem Fourier_eq_planarTrigSum (n : ℕ) (v : Word n → ℂ) :
    Fourier n v = planarTrigSum ((4:ℝ)^n) (fun w => -3*diffPrefixCode n w.1)
      (fun w => -3*diffPrefixCode n w.2) v := by
  funext x y
  simp only [Fourier,planarTrigSum,center,ite_true,ite_false,Bool.false_eq_true,
    atom_center_eq_period]

theorem continuous_Fourier_uncurry (n : ℕ) (v : Word n → ℂ) : Continuous (Function.uncurry (Fourier n v)) := by
  rw [Fourier_eq_planarTrigSum]
  exact continuous_planarTrigSum _ _ _ _

theorem Fourier_period_l2 (n : ℕ) (v : Word n → ℂ) :
    (∫ x in (0:ℝ)..(4:ℝ)^n, ∫ y in (0:ℝ)..(4:ℝ)^n, ‖Fourier n v x y‖^2) =
      ((4:ℝ)^n)^2 * ∑ w, ‖v w‖^2 := by
  rw [Fourier_eq_planarTrigSum]
  apply planarTrigSum_period_l2 (by positivity)
  intro w v h
  refine Prod.ext (diffPrefixCode_injective n ?_) (diffPrefixCode_injective n ?_)
  · exact mul_left_cancel₀ (by norm_num : (-3:ℤ) ≠ 0) (congrArg Prod.fst h)
  · exact mul_left_cancel₀ (by norm_num : (-3:ℤ) ≠ 0) (congrArg Prod.snd h)

theorem transform_period_l2 {p : Law} (hp : Probability p) (n : ℕ) :
    (∫ x in (0:ℝ)..(4:ℝ)^n, ∫ y in (0:ℝ)..(4:ℝ)^n, ‖transform p n x y‖^2) =
      ((4:ℝ)^n)^2 * collision p n := by
  unfold transform
  rw [Fourier_period_l2,← wordWeight_sq_sum p n]
  simp_rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (wordWeight_nonneg hp n _)]

end Favard.CorrelatedPlanar
