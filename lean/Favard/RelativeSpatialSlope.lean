import Favard.RelativeSpatialSquare
import Favard.InverseSlopeMap

/-! The relative square increment with the paper's original unnormalized dt measure. -/
noncomputable section
open MeasureTheory Set
namespace Favard

/-- Equation (2) of relative-moments for the actual directional energy rates. -/
theorem relative_square_increment_slope {a b : ℝ} (ha : 1/2<a) (hab : a<b) (hb : b≤1)
    {m k : ℕ} (hkm : k≤m) :
    (∫ t in Icc a b, ((energyIncrement (m+k+1) t - energyIncrement (m+k) t)/energyIncrement m t)^2) ≤
      (4*(relativeSpatialConstant (a/(1+a)) (b/(1+b)) (6*(a/(1+a))-2)*(20*relativeBandConstant)))*
        (9/16:ℝ)^k := by
  let c := a/(1+a)
  let d := b/(1+b)
  let G (z : ℝ) := ((triangleKernel (m+k+1) z-triangleKernel (m+k) z)/triangleKernel m z)^2
  obtain ⟨hc,hcd,hd⟩ := compact_slope_endpoints ha hab hb
  change 1/3<c at hc
  change c<d at hcd
  change d≤1/2 at hd
  have hD (z) (hz : z ∈ Icc c d) : 0 < triangleKernel m z := by
    rw [triangleKernel_eq_relativeProfile]
    apply div_pos (relativeProfile_pos m ⟨hc.le.trans hz.1,hz.2.trans hd⟩ (ε := 6*c-2)
      (by linarith) ?_) (by norm_num)
    rw [abs_of_nonneg (by linarith [hz.2] : 0 ≤ 3-6*z)]
    linarith [hz.1]
  have hcG : ContinuousOn G (Icc c d) :=
    (((continuous_triangleKernel _).continuousOn.sub (continuous_triangleKernel _).continuousOn).div
      (continuous_triangleKernel _).continuousOn (fun z hz => (hD z hz).ne')).pow 2
  have hs := (compact_slope_integral_compare ha.le hab.le hb hcG (fun _ _ => sq_nonneg _)).2
  have he : (∫ t in Icc a b, ((energyIncrement (m+k+1) t-energyIncrement (m+k) t)/energyIncrement m t)^2) =
      ∫ t in Icc a b, G (t/(1+t)) := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro t ht
    simp only [G, energyIncrement_eq_triangleKernel _ (ha.le.trans ht.1) (ht.2.trans hb)]
  rw [he]
  exact hs.trans ((mul_le_mul_of_nonneg_left (relative_square_increment_z hkm hc hcd hd)
    (by norm_num : (0:ℝ)≤4)).trans_eq (mul_assoc _ _ _).symm)

/-- On each compact slope interval there is one constant for every legal scale split,
including the equal split. -/
theorem exists_relative_square_increment_bound {a b : ℝ} (ha : 1/2<a) (hab : a<b) (hb : b≤1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m k : ℕ), k≤m →
      (∫ t in Icc a b, |(energyIncrement (m+k+1) t-energyIncrement (m+k) t)/energyIncrement m t|^2) ≤
        C*(9/16:ℝ)^k := by
  let c := a/(1+a)
  let d := b/(1+b)
  let R := 4*(relativeSpatialConstant c d (6*c-2)*(20*relativeBandConstant))
  refine ⟨max R 1, (zero_lt_one.trans_le (le_max_right _ _)), fun m k hk => ?_⟩
  simp only [sq_abs]
  exact (relative_square_increment_slope ha hab hb hk).trans (mul_le_mul_of_nonneg_right (le_max_left R 1) (by positivity))

end Favard
