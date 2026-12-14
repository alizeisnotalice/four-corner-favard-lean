import Favard.CorrelatedPlanarTruncate
import Favard.TentTransform
import Mathlib.Analysis.Calculus.MeanValue

/-! Fourier symbols for successive correlated triangular averages. -/
noncomputable section
open Finset Set
open scoped FourierTransform
namespace Favard.CorrelatedPlanar

set_option maxHeartbeats 1200000

def tentSymbol (n : ℕ) (s : ℝ) : ℂ := (Real.sinc (Real.pi*(s/(4:ℝ)^n)) : ℂ)^2

def projection (p : Law) (n : ℕ) (z s : ℝ) : ℂ :=
  transform p n (z*s) ((1-z)*s)

def projectedDiff (p : Law) (n : ℕ) (z s : ℝ) : ℂ :=
  projection p (n+1) z s * tentSymbol (n+1) s - projection p n z s * tentSymbol n s

def angleGrad (p : Law) (n : ℕ) (z s : ℝ) : ℂ :=
  (s:ℂ) * (gradient false p n (z*s) ((1-z)*s) - gradient true p n (z*s) ((1-z)*s))

private theorem atom_angle_hasDerivAt (a b s z : ℝ) :
    HasDerivAt (fun w : ℝ => fourierAtom a (w*s) * fourierAtom b ((1-w)*s))
      ((s:ℂ)*(phaseRate a-phaseRate b)*(fourierAtom a (z*s)*fourierAtom b ((1-z)*s))) z := by
  have h₁' : HasDerivAt (fun w : ℝ => w*s) s z := by
    simpa using (hasDerivAt_id z).mul_const s
  have h₂' : HasDerivAt (fun w : ℝ => (1-w)*s) (-s) z := by
    simpa using (((hasDerivAt_const z (1:ℝ)).sub (hasDerivAt_id z)).mul_const s)
  have h₁ := (fourierAtom_hasDerivAt a (z*s)).scomp z h₁'
  have h₂ := (fourierAtom_hasDerivAt b ((1-z)*s)).scomp z h₂'
  convert h₁.mul h₂ using 1 <;> try rfl
  simp only [Complex.real_smul, Function.comp_apply, Complex.ofReal_neg]
  ring

theorem projection_hasDerivAt (p : Law) (n : ℕ) (z s : ℝ) :
    HasDerivAt (fun w => projection p n w s) (angleGrad p n z s) z := by
  unfold projection transform angleGrad gradient Fourier
  convert (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
    (atom_angle_hasDerivAt (center false n i) (center true n i) s z).const_mul
      (wordWeight p n i : ℂ))) using 1
  · funext w
    exact sum_congr rfl fun _ _ => mul_assoc _ _ _
  · rw [← sum_sub_distrib, mul_sum]
    exact sum_congr rfl fun _ _ => by ring

def letterProjection (p : Digit → ℝ) (z s : ℝ) : ℂ :=
  letter p (z*s) ((1-z)*s)

def letterAngleGrad (p : Digit → ℝ) (z s : ℝ) : ℂ :=
  ∑ d, (p d : ℂ)*((s:ℂ)*(phaseRate (digitPosition false d)-phaseRate (digitPosition true d))*
    (fourierAtom (digitPosition false d) (z*s)*fourierAtom (digitPosition true d) ((1-z)*s)))

theorem letterProjection_hasDerivAt (p : Digit → ℝ) (z s : ℝ) :
    HasDerivAt (fun w => letterProjection p w s) (letterAngleGrad p z s) z := by
  unfold letterProjection letter letterAngleGrad
  convert (HasDerivAt.fun_sum (u := Finset.univ) (fun d _ =>
    (atom_angle_hasDerivAt (digitPosition false d) (digitPosition true d) s z).const_mul
      (p d : ℂ))) using 1
  funext w
  exact sum_congr rfl fun _ _ => mul_assoc _ _ _

private theorem norm_atom_sub_one_le (a x : ℝ) : ‖fourierAtom a x - 1‖ ≤ 2*Real.pi*|a| * |x| := by
  have hd (u : ℝ) (_ : u ∈ (Set.univ : Set ℝ)) :=
    (fourierAtom_hasDerivAt a u).differentiableAt
  have h := (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    (C := 2*Real.pi*|a|) hd (fun u _ => by
      rw [(fourierAtom_hasDerivAt a u).deriv, norm_mul, norm_phaseRate, norm_fourierAtom, one_mul])
    (Set.mem_univ (0:ℝ)) (Set.mem_univ x)
  simpa [fourierAtom,phaseRate,Real.norm_eq_abs] using h

theorem letterProjection_sub_one_le {p : Digit → ℝ} (hp : ∀ d, 0 ≤ p d)
    (hs : ∑ d, p d = 1) {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) (t : ℝ) :
    ‖letterProjection p z t - 1‖ ≤ 2*Real.pi*|t| := by
  have hsum : (∑ d, (p d : ℂ)) = 1 := by exact_mod_cast hs
  unfold letterProjection letter
  rw [← hsum, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have hterm (d : Digit) :
      ‖(p d : ℂ)*fourierAtom (digitPosition false d) (z*t)*
          fourierAtom (digitPosition true d) ((1-z)*t) - (p d : ℂ)‖ ≤ p d*(2*Real.pi*|t|) := by
    let a := fourierAtom (digitPosition false d) (z*t)
    let b := fourierAtom (digitPosition true d) ((1-z)*t)
    have ha : ‖a-1‖ ≤ (2*Real.pi*(3/4))*(z*|t|) := by
      refine (norm_atom_sub_one_le _ _).trans ?_
      rw [abs_mul,abs_of_nonneg hz.1]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (digitPosition_abs_le false d) (by positivity)) (mul_nonneg hz.1 (abs_nonneg _))
    have hb : ‖b-1‖ ≤ (2*Real.pi*(3/4))*((1-z)*|t|) := by
      refine (norm_atom_sub_one_le _ _).trans ?_
      rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hz.2)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (digitPosition_abs_le true d) (by positivity))
        (mul_nonneg (sub_nonneg.mpr hz.2) (abs_nonneg _))
    change ‖(p d : ℂ)*a*b - (p d : ℂ)‖ ≤ _
    rw [show (p d : ℂ)*a*b - (p d : ℂ) = (p d : ℂ)*((a-1)*b+(b-1)) by ring,
      norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hp d)]
    refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (hp d)
    rw [norm_mul, show ‖b‖ = 1 from norm_fourierAtom _ _,mul_one]
    linarith only [ha,hb,mul_nonneg Real.pi_pos.le (abs_nonneg t)]
  calc
    _ ≤ ∑ d, p d*(2*Real.pi*|t|) := sum_le_sum fun d _ => hterm d
    _ = _ := by rw [← sum_mul,hs,one_mul]

theorem norm_letterAngleGrad_le {p : Digit → ℝ} (hp : ∀ d, 0 ≤ p d)
    (hs : ∑ d, p d = 1) (z t : ℝ) :
    ‖letterAngleGrad p z t‖ ≤ (4*Real.pi)*|t| := by
  unfold letterAngleGrad
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ d, p d*((4*Real.pi)*|t|) := by
      refine sum_le_sum fun d _ => ?_
      rw [norm_mul,norm_mul,norm_mul,norm_mul,norm_fourierAtom,norm_fourierAtom,one_mul,mul_one,
        Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (hp d)]
      apply mul_le_mul_of_nonneg_left _ (hp d)
      rw [mul_comm (4*Real.pi) |t|]
      refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (abs_nonneg _)
      rw [norm_phaseRate,norm_phaseRate,← mul_add]
      have h := add_le_add (digitPosition_abs_le false d) (digitPosition_abs_le true d)
      nlinarith only [mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2*Real.pi), Real.pi_pos]
    _ = _ := by rw [← sum_mul,hs,one_mul]

def multiplier (p : Law) (n : ℕ) (z s : ℝ) : ℂ :=
  tentSymbol (n+1) s * letterProjection (p n) z (invScale n*s) - tentSymbol n s

def multiplierGrad (p : Law) (n : ℕ) (z s : ℝ) : ℂ :=
  tentSymbol (n+1) s * letterAngleGrad (p n) z (invScale n*s)

theorem multiplier_hasDerivAt (p : Law) (n : ℕ) (z s : ℝ) :
    HasDerivAt (fun w => multiplier p n w s) (multiplierGrad p n z s) z := by
  unfold multiplier multiplierGrad
  exact ((letterProjection_hasDerivAt _ _ _).const_mul _).sub_const _

theorem projectedDiff_eq (p : Law) (n : ℕ) (z s : ℝ) :
    projectedDiff p n z s = projection p n z s * multiplier p n z s := by
  unfold projectedDiff projection multiplier letterProjection
  rw [transform_succ, show invScale n*(z*s) = z*(invScale n*s) by ring,
    show invScale n*((1-z)*s) = (1-z)*(invScale n*s) by ring]
  ring

def projectedGrad (p : Law) (n : ℕ) (z s : ℝ) : ℂ :=
  angleGrad p n z s * multiplier p n z s + projection p n z s * multiplierGrad p n z s

theorem projectedDiff_hasDerivAt (p : Law) (n : ℕ) (z s : ℝ) :
    HasDerivAt (fun w => projectedDiff p n w s) (projectedGrad p n z s) z := by
  simp only [projectedDiff_eq,projectedGrad]
  exact (projection_hasDerivAt _ _ _ _).mul (multiplier_hasDerivAt _ _ _ _)

end Favard.CorrelatedPlanar
