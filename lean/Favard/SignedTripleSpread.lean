import Favard.SignedTripleChart
import Mathlib.Algebra.BigOperators.Expect

/-! Finite averaging over the angular windows of active prefixes. -/
noncomputable section
open Set MeasureTheory Finset
open scoped Classical BigOperators
namespace Favard.TripleGeometry

def spreadWindow (d c : ℝ) : Set ℝ := Icc (c-d) (c+d)

def spreadHit (d c : ℝ) (A : Prop) (z : ℝ) : ℝ :=
  (spreadWindow d c).indicator (fun _ => if A then 1 else 0) z

private theorem spreadHit_mul_integrable {I : Set ℝ} {f : ℝ → ℝ} (hf : IntegrableOn f I)
    (d c : ℝ) (A : Prop) : IntegrableOn (fun z => spreadHit d c A z * f z) I := by
  unfold spreadHit
  rw [show (fun z => (spreadWindow d c).indicator (fun _ => if A then 1 else 0) z * f z)
      = (spreadWindow d c).indicator (fun z => (if A then 1 else 0 : ℝ)*f z) by
      funext z; by_cases hz : z ∈ spreadWindow d c <;> simp [hz]]
  exact (hf.const_mul _).indicator measurableSet_Icc

/-- If a random prefix occupies any fixed neighboring angle with probability
at most C d², averaging over the individual angular windows costs at most C/2. -/
theorem signedPrefix_spread_bound {ι : Type*} [Fintype ι] {d C : ℝ}
    (hd : 0 < d) (c : ι → ℝ) (A : ι → Prop) (I : Set ℝ) {f : ℝ → ℝ}
    (hI : MeasurableSet I) (hf : IntegrableOn f I) (hf₀ : ∀ z ∈ I, 0 ≤ f z)
    (hsub : ∀ i, A i → spreadWindow d (c i) ⊆ I)
    (hoccup : ∀ z ∈ I, (𝔼 i, spreadHit d (c i) (A i) z) ≤ C*d^2) :
    (𝔼 i, if A i then d⁻¹*((∫ z in spreadWindow d (c i), f z)/(2*d)) else 0) ≤
      (C/2)*(∫ z in I, f z) := by
  classical
  set F : ι → ℝ → ℝ := fun i z => spreadHit d (c i) (A i) z * f z
  have hF (i : ι) : IntegrableOn (F i) I := spreadHit_mul_integrable hf _ _ _
  have hline (i : ι) : (∫ z in I, F i z) =
      if A i then (∫ z in spreadWindow d (c i), f z) else 0 := by
    by_cases hA : A i
    · simp only [F,spreadHit,hA,ite_true,show (fun z => (spreadWindow d (c i)).indicator
          (fun _ => (1:ℝ)) z * f z) = (spreadWindow d (c i)).indicator f by
        funext z; by_cases hz : z ∈ spreadWindow d (c i) <;> simp [hz]]
      rw [setIntegral_indicator (show MeasurableSet (spreadWindow d (c i)) from measurableSet_Icc),
        inter_eq_right.mpr (hsub i hA)]
    · simp [F,spreadHit,hA]
  have he : (𝔼 i, ∫ z in I, F i z) = ∫ z in I, (𝔼 i, F i z) := by
    simp_rw [Fintype.expect_eq_sum_div_card,div_eq_mul_inv]
    rw [integral_mul_const,← integral_finsetSum _ (fun i _ => hF i)]
  have hInt : IntegrableOn (fun z => (𝔼 i, F i z)) I := by
    simp_rw [Fintype.expect_eq_sum_div_card,div_eq_mul_inv]
    exact (integrable_finsetSum Finset.univ (fun i _ => hF i)).mul_const _
  have hint : (∫ z in I, (𝔼 i, F i z)) ≤ (C*d^2)*(∫ z in I, f z) := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on hInt (hf.const_mul _) ?_ ?_
    · exact hI
    · intro z hz
      rw [show (𝔼 i, F i z) = (𝔼 i, spreadHit d (c i) (A i) z)*f z by
        exact (Finset.expect_mul _ _ _).symm]
      exact mul_le_mul_of_nonneg_right (hoccup z hz) (hf₀ z hz)
  calc
    _ = (2*d^2)⁻¹*(𝔼 i, ∫ z in I, F i z) := by
      rw [Finset.mul_expect]
      apply Finset.expect_congr rfl
      intro i _
      rw [hline]
      by_cases hA : A i <;> simp [hA] <;> field_simp [hd.ne']
    _ ≤ (2*d^2)⁻¹*((C*d^2)*(∫ z in I, f z)) := by
      rw [he]
      exact mul_le_mul_of_nonneg_left hint (by positivity)
    _ = _ := by field_simp [hd.ne']

end Favard.TripleGeometry
