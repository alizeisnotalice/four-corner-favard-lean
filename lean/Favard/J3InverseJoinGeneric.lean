import Favard.J3InverseJoin

/-! Compose verified spatial bounds from different parameter meshes. -/
noncomputable section
open Set
namespace Favard.J3InverseJoin

theorem restrict {ε grid lower upper lower' upper' rate : ℝ}
    (hl : lower ≤ lower') (hu : upper' ≤ upper)
    (cert : InverseMomentOn ε grid lower upper rate) :
    InverseMomentOn ε grid lower' upper' rate := by
  obtain ⟨K,hK,hbound⟩ := cert
  refine ⟨K,hK,?_⟩
  intro z hz n
  exact hbound z ⟨hl.trans hz.1, hz.2.trans hu⟩ n

theorem scaleGrid {ε grid lower upper rate factor : ℝ}
    (hfactor : 0 < factor) (cert : InverseMomentOn ε grid lower upper rate) :
    InverseMomentOn ε (factor*grid) (factor*lower) (factor*upper) rate := by
  obtain ⟨K,hK,hbound⟩ := cert
  refine ⟨K,hK,?_⟩
  intro z hz n
  have hl : factor*lower ≤ factor*(grid*(3*z)) := by
    simpa only [mul_assoc] using hz.1
  have hu : factor*(grid*(3*z)) ≤ factor*upper := by
    simpa only [mul_assoc] using hz.2
  exact hbound z ⟨le_of_not_gt (fun h => (not_lt_of_ge hl) (mul_lt_mul_of_pos_left h hfactor)),
    le_of_not_gt (fun h => (not_lt_of_ge hu) (mul_lt_mul_of_pos_left h hfactor))⟩ n

theorem appendRescaled {ε grid sourceGrid lower upper a b next ρ σ : ℝ}
    (hGrid : 0 < grid) (hSource : 0 < sourceGrid)
    (hρ : 0 ≤ ρ) (hRate : ρ ≤ σ)
    (hOverlap : (grid/sourceGrid)*a ≤ upper)
    (hEnd : (grid/sourceGrid)*b = next)
    (left : InverseMomentOn ε grid lower upper σ)
    (right : InverseMomentOn ε sourceGrid a b ρ) :
    InverseMomentOn ε grid lower next σ := by
  have converted := scaleGrid (div_pos hGrid hSource) (increaseRate hρ hRate right)
  rw [div_mul_cancel₀ _ hSource.ne', hEnd] at converted
  exact join (hρ.trans hRate) hOverlap left converted

end Favard.J3InverseJoin
