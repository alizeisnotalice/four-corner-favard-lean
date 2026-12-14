import Favard.BalancedFlatZones
import Favard.BalancedFlatCompactActual

/-! The real step functions associated to checked integer vectors. -/
namespace Favard.BalancedRows

open MeasureTheory Filter Favard.BalancedSchedule

theorem flatOperator_eq_actual (δ : ℝ) (g : ℝ → ℝ) (x : ℝ) :
    flatOperator δ g x = tiltTransfer (3/2-δ) 0 g x := by
  rw [← FlatCompact.Q_eq_flatTransfer, flatOperator, Fintype.sum_prod_type]
  norm_num [FlatCompact.Q, FlatCompact.qp, shift, digitValue, digitWeight, Fin.sum_univ_three]
  ring_nf

theorem stepProfile_measurable (R : Nat) (v : Nat → Nat) : Measurable (stepProfile R v) := by
  have h₁ : Measurable (fun x : ℝ => (R:ℝ)*|x|) :=
    measurable_const.mul continuous_abs.measurable
  have h₂ : Measurable (fun x : ℝ => ⌊(R:ℝ)*|x|⌋) := h₁.floor
  change Measurable (fun x : ℝ => ((cell R v (⌊(R:ℝ)*|x|⌋ : ℤ).toNat : Nat) : ℝ))
  exact (Measurable.of_discrete (f := fun z : Int => (cell R v z.toNat : ℝ))).comp h₂

private theorem step_index_lt {R : Nat} (hR : 0 < R) {x : ℝ} (hx : |x| < 1) :
    ⌊(R:ℝ)*|x|⌋.toNat < R := by
  have hR' : (0:ℝ) < R := by exact_mod_cast hR
  have h₀ : 0 ≤ ⌊(R:ℝ)*|x|⌋ := Int.floor_nonneg.mpr (mul_nonneg hR'.le (abs_nonneg _))
  have hi : ⌊(R:ℝ)*|x|⌋ < (R:ℤ) := Int.floor_lt.mpr (by
    push_cast; exact mul_lt_of_lt_one_right hR' hx)
  omega

theorem upper_one_le {r : Row} {hi : Nat → Nat} (hR : 0 < r.R)
    (hhi : UpperChecked r hi) {x : ℝ} (hx : |x| < 1) : 1 ≤ stepProfile r.R hi x := by
  have h := step_index_lt hR hx
  have hh := (hhi _ h).1
  unfold stepProfile
  rw [cell, ite_eq_left h]
  exact_mod_cast (show 1 ≤ hi ⌊(r.R:ℝ)*|x|⌋.toNat by omega)

theorem lower_one_le {r : Row} {lo : Nat → Nat} (hR : 0 < r.R)
    (hlo : LowerChecked r lo) {x : ℝ} (hx : |x| < 7/8) : 1 ≤ stepProfile r.R lo x := by
  have h := step_index_lt hR (hx.trans (by norm_num))
  have hj : (↑⌊(r.R:ℝ)*|x|⌋.toNat : ℝ) ≤ r.R*|x| := by
    have h₀ : 0 ≤ ⌊(r.R:ℝ)*|x|⌋ := Int.floor_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _))
    have he : ((⌊(r.R:ℝ)*|x|⌋.toNat : Nat):Int) = ⌊(r.R:ℝ)*|x|⌋ := Int.toNat_of_nonneg h₀
    have he' : ((⌊(r.R:ℝ)*|x|⌋.toNat : Nat):ℝ) = (⌊(r.R:ℝ)*|x|⌋:Int) := by exact_mod_cast he
    rw [he']
    exact Int.floor_le _
  have hj' : 8 * ⌊(r.R:ℝ)*|x|⌋.toNat < 7*r.R := by
    have hR' : (0:ℝ) < r.R := by exact_mod_cast hR
    exact_mod_cast (show (8:ℝ)*(↑⌊(r.R:ℝ)*|x|⌋.toNat:ℝ) < 7*(r.R:ℝ) by
      nlinarith only [hj,mul_lt_mul_of_pos_left hx hR'])
  have hh := (hlo.2 _ h).1 hj'
  unfold stepProfile
  rw [cell, ite_eq_left h]
  exact_mod_cast (show 1 ≤ lo ⌊(r.R:ℝ)*|x|⌋.toNat by omega)

theorem stepProfile_le {R B : Nat} {v : Nat → Nat}
    (hB : ∀ j < R, v j ≤ B) (x : ℝ) : stepProfile R v x ≤ B := by
  unfold stepProfile cell
  split
  · exact_mod_cast hB _ ‹_›
  · positivity

theorem lower_tent_of_checked {r : Row} {lo : Nat → Nat} {B : Nat} (hR : 0 < r.R)
    (hlo : LowerChecked r lo) (hB : ∀ j < r.R, lo j ≤ B) (x : ℝ) :
    stepProfile r.R lo x ≤ (B:ℝ)*r.R*FlatCompact.triangle x := by
  have hR' : (0:ℝ) < r.R := by exact_mod_cast hR
  have hB' : (0:ℝ) ≤ B := Nat.cast_nonneg _
  have htri : 0 ≤ FlatCompact.triangle x := le_max_right _ _
  by_cases hout : 1 ≤ |x|
  · rw [stepProfile_zero _ hout]
    positivity
  by_cases hsmall : (r.R:ℝ) - 1 ≤ r.R*|x|
  · let j := ⌊(r.R:ℝ)*|x|⌋.toNat
    have hj : j < r.R := step_index_lt hR (lt_of_not_ge hout)
    have hle : ((r.R-1:Nat):ℤ) ≤ ⌊(r.R:ℝ)*|x|⌋ := by
      apply Int.le_floor.mpr
      push_cast
      rw [Nat.cast_sub (show 1 ≤ r.R by omega), Nat.cast_one]
      exact hsmall
    have hj' : j = r.R-1 := by dsimp [j] at *; omega
    change (cell r.R lo j : ℝ) ≤ _
    rw [cell, ite_eq_left hj, hj', hlo.1]
    positivity
  · refine (stepProfile_le hB x).trans ?_
    rw [FlatCompact.triangle, max_eq_left (sub_nonneg.mpr (lt_of_not_ge hout).le)]
    have hl : 1 ≤ (r.R:ℝ)*(1-|x|) := by have hs := lt_of_not_ge hsmall; nlinarith only [hs]
    have hmul := mul_le_mul_of_nonneg_left hl hB'
    nlinarith only [hmul]

theorem checked_actual_exp (r : Row) (lo hi : Nat → Nat) (hR : 0 < r.R)
    (he : r.R % 2 = 0) (hlo : LowerChecked r lo) (hhi : UpperChecked r hi)
    {δ η : ℝ} (hη : Zones η r.ppm)
    (hδ : (r.a:ℝ) ≤ r.R*δ ∧ (r.R:ℝ)*δ ≤ r.b) (h₀ : 0 ≤ δ) (h₁ : δ ≤ 19/92160) :
    ∀ᵐ x : ℝ, Real.exp (-η)*stepProfile r.R lo x ≤ tiltTransfer (3/2-δ) 0 (stepProfile r.R lo) x ∧
      tiltTransfer (3/2-δ) 0 (stepProfile r.R hi) x ≤ Real.exp η*stepProfile r.R hi x := by
  have hppm : r.ppm ≤ 1000000 := by
    rcases hη with ⟨_,hp⟩|⟨_,hp⟩ <;> rw [hp] <;> decide
  have hab := checked_ae r lo hi hR he hppm hlo hhi hδ (by linarith) (by linarith)
  have hc := zone_comparison hη
  filter_upwards [hab] with x hx
  rw [← flatOperator_eq_actual, ← flatOperator_eq_actual]
  exact ⟨(mul_le_mul_of_nonneg_right hc.1 (stepProfile_nonneg ..)).trans hx.1,
    hx.2.trans (mul_le_mul_of_nonneg_right hc.2 (stepProfile_nonneg ..))⟩

#print axioms checked_actual_exp

end Favard.BalancedRows
