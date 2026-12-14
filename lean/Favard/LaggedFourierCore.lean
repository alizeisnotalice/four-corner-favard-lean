import Favard.LaggedTilt
import Favard.DigitFourier
import Favard.TentTransform

/-! The full atom of one correlated digit and its successive-level
triangular-kernel multiplier. No one-letter product law is required. -/
noncomputable section
open MeasureTheory Finset Set
open scoped FourierTransform
namespace Favard

def laggedPlanarLetter (h ξ η : ℝ) : ℂ :=
  ∑ i : Fin 3, ∑ j : Fin 3,
    (laggedTiltProb h i j : ℂ)*
      fourierAtom (-(3/4)*(transferStep i*ξ+transferStep j*η)) 1

def laggedPlanarSymbol (h : ℝ) : ℕ → ℝ → ℝ → ℂ
  | 0, _, _ => 1
  | b+1, ξ, η => laggedPlanarLetter h ξ η * laggedPlanarSymbol h b (ξ/4) (η/4)

def laggedProjectedSymbol (h : ℝ) (b : ℕ) (z s : ℝ) : ℂ :=
  laggedPlanarSymbol h b (z*s) ((1-z)*s) *
    (Real.sinc (Real.pi*(s/(4:ℝ)^b)) : ℂ)^2

theorem laggedComplexFourier_integral (f : ℝ → ℂ) (s : ℝ) :
    𝓕 f s = ∫ x, fourierAtom x s*f x := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  refine congrArg (fun g : ℝ → ℂ => ∫ x, g x) ?_
  funext x
  simp only [fourierAtom,phaseRate,smul_eq_mul]
  congr 2
  push_cast
  ring

private theorem lagged_fourier_affine (f : ℝ → ℂ) (c s : ℝ) :
    𝓕 (fun x => f (4*x+c)) s =
      (1/4:ℂ)*fourierAtom (-c/4) s*𝓕 f (s/4) := by
  rw [laggedComplexFourier_integral,laggedComplexFourier_integral]
  let G (y : ℝ) : ℂ := fourierAtom y (s/4)*f y
  have hp (x : ℝ) : fourierAtom x s =
      fourierAtom (-c/4) s*fourierAtom (4*x+c) (s/4) := by
    unfold fourierAtom phaseRate
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hpoint : (fun x => fourierAtom x s*f (4*x+c)) =
      fun x => fourierAtom (-c/4) s*G (4*x+c) := by
    funext x
    rw [hp x]
    unfold G
    ring
  have hscale := Measure.integral_comp_mul_left (fun y => G (y+c)) (4:ℝ)
  have htranslate : (∫ y, G (y+c)) = ∫ y, G y := integral_add_right_eq_self G c
  rw [htranslate,abs_of_pos (by norm_num : (0:ℝ)<(4:ℝ)⁻¹),Complex.real_smul] at hscale
  rw [hpoint,integral_const_mul,hscale]
  change fourierAtom (-c/4) s*((↑((4:ℝ)⁻¹):ℂ)*(∫ y, G y)) = _
  norm_num [G]
  ring

private theorem integrable_lagged_affine {f : ℝ → ℂ} (hf : Integrable f) (c : ℝ) :
    Integrable (fun x => f (4*x+c)) := by
  have h : Integrable (fun y => f (y+c)) := by simpa only [sub_neg_eq_add] using hf.comp_sub_right (-c)
  exact h.comp_mul_left' (by norm_num : (4:ℝ)≠0)

private theorem laggedComplex_atom_mul {f : ℝ → ℂ} (hf : Integrable f) (s : ℝ) :
    Integrable (fun x => fourierAtom x s*f x) := by
  have hc : Continuous (fun x => fourierAtom x s) := by unfold fourierAtom phaseRate; fun_prop
  apply (hf.norm).mono' ((hc.aestronglyMeasurable.mul hf.aestronglyMeasurable))
  exact ae_of_all _ (fun x => by
    change ‖fourierAtom x s*f x‖ ≤ ‖f x‖
    rw [norm_mul,norm_fourierAtom,one_mul])

theorem integrable_laggedMixedTent (P : List ℝ) (U : ℝ) :
    Integrable (fun x => (laggedMixedTransfer U P tent x : ℂ)) := by
  induction P with
  | nil =>
    have ht : Continuous (fun x => (tent x : ℂ)) := by unfold tent; fun_prop
    exact ht.integrable_of_hasCompactSupport (HasCompactSupport.intro
      (isCompact_Icc (a:=(-1:ℝ)) (b:=1)) (fun x hx => by
        have h : 1 ≤ |x| := le_of_not_ge (fun hu => hx (by
          exact abs_le.1 hu))
        simp [tent,max_eq_right (sub_nonpos.mpr h)]))
  | cons h P ih =>
    let F (i j : Fin 3) (x : ℝ) :=
      (laggedMixedTransfer U P tent (4*x+transferStep i*U+transferStep j*(3-U)) : ℂ)
    have hf (i j : Fin 3) : Integrable (F i j) := by
      simpa only [F,add_assoc] using integrable_lagged_affine ih (transferStep i*U+transferStep j*(3-U))
    have he : (fun x => (laggedMixedTransfer U (h::P) tent x : ℂ)) =
        fun x => 4*∑ i : Fin 3, ∑ j : Fin 3, (laggedTiltProb h i j : ℂ)*F i j x := by
      funext x
      unfold laggedMixedTransfer laggedTiltedTransfer F
      push_cast
      simp only [add_assoc]
    rw [he]
    exact (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (hf i j).const_mul _).const_mul _

private theorem fourier_lagged_step (h z s : ℝ) {f : ℝ → ℝ}
    (hf : Integrable (fun x => (f x : ℂ))) :
    𝓕 (fun x => (laggedTiltedTransfer h (3*z) f x : ℂ)) s =
      laggedPlanarLetter h (z*s) ((1-z)*s)*𝓕 (fun x => (f x : ℂ)) (s/4) := by
  let a (i j : Fin 3) := transferStep i*(3*z)+transferStep j*(3-3*z)
  let p (i j : Fin 3) : ℂ := laggedTiltProb h i j
  let F (i j : Fin 3) (x : ℝ) := fourierAtom x s*(f (4*x+a i j) : ℂ)
  have hfI (i j : Fin 3) : Integrable (F i j) := laggedComplex_atom_mul (integrable_lagged_affine hf _) _
  have he : (fun x => fourierAtom x s*(laggedTiltedTransfer h (3*z) f x : ℂ)) =
      fun x => 4*∑ i : Fin 3, ∑ j : Fin 3, p i j*F i j x := by
    funext x
    unfold laggedTiltedTransfer
    dsimp only [a,p,F]
    push_cast
    simp only [mul_sum,add_assoc,mul_left_comm (fourierAtom x s),mul_assoc]
  have hphase (i j : Fin 3) : fourierAtom (-a i j/4) s =
      fourierAtom (-(3/4)*(transferStep i*(z*s)+transferStep j*((1-z)*s))) 1 := by
    unfold a fourierAtom phaseRate
    congr 1
    push_cast
    ring
  have hin (i j : Fin 3) :
      (∫ x, F i j x) = (1/4:ℂ)*fourierAtom (-a i j/4) s*𝓕 (fun x => (f x : ℂ)) (s/4) := by
    unfold F
    rw [← laggedComplexFourier_integral]
    exact lagged_fourier_affine (fun x => (f x : ℂ)) (a i j) s
  rw [laggedComplexFourier_integral,he,integral_const_mul,
    integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => (hfI i j).const_mul _))]
  simp_rw [integral_finsetSum _ (fun j _ => (hfI _ j).const_mul _),integral_const_mul,hin,hphase]
  unfold laggedPlanarLetter
  rw [Finset.sum_mul,Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  rw [Finset.sum_mul,Finset.mul_sum]
  apply sum_congr rfl
  intro j _
  ring

theorem fourier_lagged_projected (h z : ℝ) (b : ℕ) (s : ℝ) :
    𝓕 (fun x => (laggedMixedTransfer (3*z) (List.replicate b h) tent x : ℂ)) s =
      laggedProjectedSymbol h b z s := by
  induction b generalizing s with
  | zero => simp [laggedMixedTransfer,laggedProjectedSymbol,laggedPlanarSymbol,fourier_tent]
  | succ b ih =>
    rw [List.replicate_succ,laggedMixedTransfer]
    rw [fourier_lagged_step h z s (integrable_laggedMixedTent (List.replicate b h) (3*z)),ih]
    unfold laggedProjectedSymbol
    change laggedPlanarLetter h (z*s) ((1-z)*s) *
      (laggedPlanarSymbol h b (z*(s/4)) ((1-z)*(s/4)) *
        (Real.sinc (Real.pi*(s/4/(4:ℝ)^b)) : ℂ)^2) =
      (laggedPlanarLetter h (z*s) ((1-z)*s) * laggedPlanarSymbol h b (z*s/4) ((1-z)*s/4)) *
        (Real.sinc (Real.pi*(s/(4:ℝ)^(b+1))) : ℂ)^2
    rw [show z*(s/4)=z*s/4 by ring,show (1-z)*(s/4)=(1-z)*s/4 by ring,
      show s/4/(4:ℝ)^b=s/(4:ℝ)^(b+1) by rw [pow_succ]; ring]
    ring

end Favard
#print axioms Favard.fourier_lagged_projected
