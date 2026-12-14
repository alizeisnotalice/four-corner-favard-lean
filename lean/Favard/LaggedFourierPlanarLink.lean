import Favard.LaggedFourierCore
import Favard.CorrelatedPlanarTruncate

/-! Identification of the physical transfer's projected Fourier symbol
with the correlated planar symbol. -/
noncomputable section
open Finset
namespace Favard

def laggedConstantLaw (h : ℝ) : CorrelatedPlanar.Law :=
  fun _ d => laggedTiltProb h d.1 d.2

theorem laggedConstantLaw_probability (h : ℝ) : CorrelatedPlanar.Probability (laggedConstantLaw h) := by
  refine ⟨fun _ d => (laggedTiltProb_pos h d.1 d.2).le,fun n => ?_⟩
  exact (Fintype.sum_prod_type _).trans (laggedTiltProb_sum h)

private theorem laggedPlanarLetter_eq_correlation (h x y : ℝ) :
    laggedPlanarLetter h x y = CorrelatedPlanar.letter (laggedConstantLaw h 0) (-x) (-y) := by
  unfold laggedPlanarLetter CorrelatedPlanar.letter
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [mul_assoc]
  fin_cases i <;> fin_cases j <;>
    norm_num [laggedConstantLaw,CorrelatedPlanar.digitPosition,transferStep,fourierAtom,phaseRate] <;> ring_nf
  all_goals first | exact Or.inl (Complex.exp_add _ _) | exact Or.inl trivial

private theorem laggedPlanarSymbol_snoc (h : ℝ) (n : ℕ) (x y : ℝ) :
    laggedPlanarSymbol h (n+1) x y = laggedPlanarSymbol h n x y *
      laggedPlanarLetter h (CorrelatedPlanar.invScale n*x) (CorrelatedPlanar.invScale n*y) := by
  induction n generalizing x y with
  | zero => simp [laggedPlanarSymbol,CorrelatedPlanar.invScale]
  | succ n ih =>
    rw [laggedPlanarSymbol,ih,laggedPlanarSymbol,CorrelatedPlanar.invScale_succ]
    rw [show CorrelatedPlanar.invScale n*(x/4)=CorrelatedPlanar.invScale n/4*x by ring,
      show CorrelatedPlanar.invScale n*(y/4)=CorrelatedPlanar.invScale n/4*y by ring]
    ring

theorem laggedPlanarSymbol_eq_correlation (h : ℝ) (n : ℕ) (x y : ℝ) :
    laggedPlanarSymbol h n x y = CorrelatedPlanar.transform (laggedConstantLaw h) n (-x) (-y) := by
  induction n with
  | zero =>
    simp [laggedPlanarSymbol,CorrelatedPlanar.transform,CorrelatedPlanar.Fourier,
      CorrelatedPlanar.center,CorrelatedPlanar.wordWeight,diffPrefixCenter,diffPrefixCode,
      fourierAtom,phaseRate]
    have hc : Fintype.card (DiffWord 0) = 1 := by decide
    rw [hc]
    norm_num
  | succ n ih =>
    rw [laggedPlanarSymbol_snoc,ih,CorrelatedPlanar.transform_succ,laggedPlanarLetter_eq_correlation]
    rw [mul_neg,mul_neg]
    rfl

theorem laggedProjectedSymbol_eq_correlation (h : ℝ) (n : ℕ) (z s : ℝ) :
    laggedProjectedSymbol h n z s =
      CorrelatedPlanar.transform (laggedConstantLaw h) n (z*(-s)) ((1-z)*(-s)) *
        (Real.sinc (Real.pi*(s/(4:ℝ)^n)) : ℂ)^2 := by
  unfold laggedProjectedSymbol
  rw [laggedPlanarSymbol_eq_correlation,mul_neg,mul_neg]

end Favard
#print axioms Favard.laggedProjectedSymbol_eq_correlation
