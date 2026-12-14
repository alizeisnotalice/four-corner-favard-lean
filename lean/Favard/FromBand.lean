import Favard.Projection
import Favard.Separation
import Favard.FoldIdentity
import Favard.FoldBounds
import Favard.FoldLimit
import Favard.Shift
import Favard.Concentration
import Favard.Shell

/-! The only analytic input to the full folding argument is the weak limit
of the basic band. The order theorem is not used as a premise here. -/
noncomputable section
open Filter Topology
namespace Favard

theorem finite_folding (n : ℕ) :
    favardLength n =
      4 / Real.pi * (∑ l ∈ Finset.range n, (1 / 8 : ℝ)^l * foldTerm n l) + foldRemainder n :=
  favardLength_eq_fold n (angular_formula n) continuous_slopeLength
    slopeLength_reflection slopeLength_separation_iterate

theorem limit_of_concentration (h : Concentration) : LimitStatement := by
  obtain ⟨C, hC, hr, hhull, hsmall⟩ := fold_bounds h continuous_slopeLength
  exact limitStatement_of_folds foldTerm foldRemainder hC
    (Eventually.of_forall finite_folding) hr (foldTerm_limit h) hhull hsmall

theorem results_of_band_mass
    (hm : Tendsto (fun n : ℕ => (n:ℝ) * band n (fun _ => 1) / Real.log n) atTop (𝓝 (9/4)))
    (he : exteriorVanishing) : OrderStatement ∧ LimitStatement := by
  have h := limit_of_concentration
    (concentration_of_mass_and_tails continuous_slopeLength slopeLength_pos hm he)
  exact ⟨order_of_limitStatement h, h⟩

end Favard
