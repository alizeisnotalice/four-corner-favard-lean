import Favard.DropStops
import Favard.Delay

/-! The actual first-heavy cutoffs turn the common Lipschitz increment
estimate into a stopping budget, uniformly in the threshold and depth. -/
noncomputable section
open MeasureTheory Finset
open scoped NNReal
namespace Favard

/-- The estimate is uniform over all spatial tests at a given depth. -/
def LocalIncrementTests (N r : ℕ) (t D : ℝ) (e : ℕ → ℝ) : Prop :=
  ∀ j ≤ N, ∀ g : ℝ → ℝ, (∀ x, |g x| ≤ 1) → LipschitzWith ((4:ℝ≥0)^j) g →
    |delayEnergy (r+j+1) t g - delayEnergy (r+j) t g -
      2*D*(∫ x, g x ∂projectionLaw t)| ≤ e j

theorem actual_delayTests (n : ℕ) {t V : ℝ} (hV : 1 ≤ V) :
    DelayTests n (fun j => stopCutoff (firstHeavy (projectionLaw t) V j)) where
  initial := stopCutoff_root _ hV
  measurable _ _ := (continuous_stopCutoff _).measurable
  bounds _ _ _ := stopCutoff_bounds _ _
  decreasing _ hj x := stopCutoff_antitone (firstHeavy_mono _ _ hj) x

/-- Uniformity of the analytic input in the test function allows the
same error sequence to serve every threshold in the stopping budget. -/
theorem actual_stopBudget {N r : ℕ} {t D : ℝ} {e : ℕ → ℝ} (ht : 0 ≤ t)
    (hD : 0 < D) (he : ∀ j ≤ N, 0 ≤ e j) (herr : (∑ j ∈ range (N+1), e j) ≤ 1)
    (hinc : LocalIncrementTests N r t D e) :
    stopBudget N t (1 + energy (r+1) t / D) := by
  apply stopBudget_of_delay (μ := projectionLaw t) hD he herr
  intro n hn hnN V hV
  let g := fun j => stopCutoff (firstHeavy (projectionLaw t) V j)
  refine ⟨g,actual_delayTests n hV,firstHeavy_cover n ht hV,?_,?_,firstHeavy_terminal_energy n r ht hV⟩
  · intro j hj
    apply hinc j (by omega)
    · intro x
      rw [abs_of_nonneg (stopCutoff_bounds _ x).1]
      exact (stopCutoff_bounds _ x).2
    · exact stopCutoff_lipschitz _ _ fun c hc => (mem_firstHeavy.mp hc).1.1
  · refine (firstHeavy_drop_energy n r ht hV).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num : (144:ℝ) ≤ 256)
      (zero_le_one.trans hV)) (zero_le_one.trans (energy_ge_one _ _))

/-- One final horizon supplies the budgets at every prefix horizon, using
the same short energy, density, and error estimates. -/
theorem actual_stopBudget_through {N r : ℕ} {t D : ℝ} {e : ℕ → ℝ} (ht : 0 ≤ t)
    (hD : 0 < D) (he : ∀ j ≤ N, 0 ≤ e j) (herr : (∑ j ∈ range (N+1), e j) ≤ 1)
    (hinc : ∀ j ≤ N, ∀ g : ℝ → ℝ, (∀ x, |g x| ≤ 1) → LipschitzWith ((4:ℝ≥0)^j) g →
      |delayEnergy (r+j+1) t g - delayEnergy (r+j) t g -
        2*D*(∫ x, g x ∂projectionLaw t)| ≤ e j) :
    ∀ m ≤ N, stopBudget m t (1 + energy (r+1) t / D) := by
  have hb := actual_stopBudget ht hD he herr hinc
  exact fun _ hm => ⟨hb.1,fun j hj hjm => hb.2 j hj (hjm.trans hm)⟩

theorem actual_directional_bound {N r : ℕ} {t D : ℝ} {e : ℕ → ℝ} (ht : 0 ≤ t)
    (hu : t ≤ 1) (hD : 0 < D) (he : ∀ j ≤ N, 0 ≤ e j)
    (herr : (∑ j ∈ range (N+1), e j) ≤ 1) (hinc : LocalIncrementTests N r t D e) :
    ∀ m ≤ N, 0 < m → (m:ℝ) * slopeLength m t ≤ 114688 * (1 + energy (r+1) t / D) :=
  fun m hm hp => stopBudget_bound hp ht hu (actual_stopBudget_through ht hD he herr hinc m hm)


end Favard
