import Favard.BalancedUpperOperator
import Favard.BalancedUpperCertified

/-! The three concrete upper tests, parameterized only by the probability law
and its twelve certified per-class upper bounds. -/
namespace Favard.BalancedRows

open Set
open scoped BigOperators

noncomputable section

def upperOperator (p : Fin 3 → Fin 3 → ℝ) (u : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  4 * ∑ i : Fin 3, ∑ j : Fin 3, p i j * f (4*x+transferStep i*u+transferStep j*(3-u))

theorem upperOperator_exp_of_wall (r : UpperRow) (hr : wallCheck r)
    (hd : 0 < r.denominator) (p : Fin 3 → Fin 3 → ℝ)
    (hp : ∀ i j, p i j ≤ (classWeight r i j:ℝ)/1000000)
    {u nu : ℝ} (hu : 1152*u ∈ Icc 1727 1728) (hnu : 0 ≤ nu)
    (hfactor : ((r.numerator:ℝ)/(1000000*r.denominator)) = ∑ j ∈ Finset.range 5, nu^j/j.factorial) :
    ∀ x : ℝ, upperOperator p u (operatorProfile r) x ≤ Real.exp nu * operatorProfile r x :=
  fun x => (scaled_upper_of_wall r hr hd p hp hu x).trans (bound_to_exp r hnu hfactor x)

theorem upper144_physical (p : Fin 3 → Fin 3 → ℝ)
    (hp : ∀ i j, p i j ≤ (classWeight row144 i j:ℝ)/1000000)
    {δ : ℝ} (hδ : δ ∈ Icc 0 (19/92160)) :
    ∀ x : ℝ, upperOperator p (3/2-δ) (operatorProfile row144) x ≤
      Real.exp (29/100) * operatorProfile row144 x :=
  upperOperator_exp_of_wall row144 upper144_checked (by decide) p hp
    (balancedDelta_in_strip hδ.1 hδ.2) (by norm_num)
    (by norm_num [row144,Finset.sum_range_succ])

theorem upper120_physical (p : Fin 3 → Fin 3 → ℝ)
    (hp : ∀ i j, p i j ≤ (classWeight row120 i j:ℝ)/1000000)
    {δ : ℝ} (hδ : δ ∈ Icc 0 (19/92160)) :
    ∀ x : ℝ, upperOperator p (3/2-δ) (operatorProfile row120) x ≤
      Real.exp (6/25) * operatorProfile row120 x :=
  upperOperator_exp_of_wall row120 upper120_checked (by decide) p hp
    (balancedDelta_in_strip hδ.1 hδ.2) (by norm_num)
    (by norm_num [row120,Finset.sum_range_succ])

theorem upper72_physical (p : Fin 3 → Fin 3 → ℝ)
    (hp : ∀ i j, p i j ≤ (classWeight row72 i j:ℝ)/1000000)
    {δ : ℝ} (hδ : δ ∈ Icc 0 (19/92160)) :
    ∀ x : ℝ, upperOperator p (3/2-δ) (operatorProfile row72) x ≤
      Real.exp (3/20) * operatorProfile row72 x :=
  upperOperator_exp_of_wall row72 upper72_checked (by decide) p hp
    (balancedDelta_in_strip hδ.1 hδ.2) (by norm_num)
    (by norm_num [row72,Finset.sum_range_succ])

end

end Favard.BalancedRows

#print axioms Favard.BalancedRows.upper144_physical
#print axioms Favard.BalancedRows.upper120_physical
#print axioms Favard.BalancedRows.upper72_physical
