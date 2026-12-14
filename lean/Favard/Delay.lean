import Favard.Stopping
import Favard.Energy

/-! Delayed telescoping in stopped-energy (7). The local increment estimate
and the spatial estimates (3), (5), (6) are separate inputs. A single error
sequence is used for every depth and every stopping threshold. -/

noncomputable section
open MeasureTheory Finset Filter
namespace Favard

/-- Localized energy in the normalized spatial coordinate. -/
def delayEnergy (i : ℕ) (t : ℝ) (g : ℝ → ℝ) : ℝ :=
  ∫ x, g x * Z i t x ^ 2

/-- The first index of Q is the energy level and the second selects the test.
Each change of test occurs at the *same* energy level on its two sides. -/
theorem delay_telescope (Q : ℕ → ℕ → ℝ) (r n : ℕ) :
    (∑ j ∈ range (n+1), (Q (r+j+1) j - Q (r+j) j)) =
      Q (r+n+1) n - Q r 0 +
        ∑ j ∈ range n, (Q (r+j+1) j - Q (r+j+1) (j+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, sum_range_succ]
    simp only [Nat.add_succ]
    ring

/-- The two inequalities in (7) preceding the spatial bounds. -/
theorem delay_sum {Q : ℕ → ℕ → ℝ} {q e : ℕ → ℝ} {r n : ℕ} {D : ℝ}
    (hD : 0 ≤ D) (hq : ∀ j ≤ n, q n ≤ q j)
    (hinc : ∀ j ≤ n, |Q (r+j+1) j - Q (r+j) j - 2*D*q j| ≤ e j) :
    2*((n:ℝ)+1)*D*q n ≤ Q (r+n+1) n - Q r 0 +
      (∑ j ∈ range n, (Q (r+j+1) j - Q (r+j+1) (j+1))) +
        ∑ j ∈ range (n+1), e j := by
  rw [← delay_telescope, ← sum_add_distrib]
  calc
    _ = ∑ _j ∈ range (n+1), 2*D*q n := by
      rw [sum_const, card_range, nsmul_eq_mul]
      push_cast
      ring
    _ ≤ ∑ j ∈ range (n+1), 2*D*q j := by
      exact sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
        (hq j (Nat.le_of_lt_succ (mem_range.mp hj))) (by positivity)
    _ ≤ _ := by
      apply sum_le_sum
      intro j hj
      linarith only [(abs_le.mp (hinc j (Nat.le_of_lt_succ (mem_range.mp hj)))).1]

/-- Conditions on the finite family of spatial cutoffs. -/
structure DelayTests (n : ℕ) (g : ℕ → ℝ → ℝ) : Prop where
  initial : g 0 = fun _ => 1
  measurable : ∀ j ≤ n, Measurable (g j)
  bounds : ∀ j ≤ n, ∀ x, 0 ≤ g j x ∧ g j x ≤ 1
  decreasing : ∀ j ≤ n, g n ≤ g j

variable {N n r : ℕ} {t D V : ℝ} {e : ℕ → ℝ} {g : ℕ → ℝ → ℝ}
  {μ : Measure ℝ} [IsFiniteMeasure μ]

/-- Formula (7), with the actual common error sum through depth N. -/
theorem delayed_energy_bound (hn : n ≤ N) (hD : 0 ≤ D) (hV : 1 ≤ V)
    (he : ∀ j ≤ N, 0 ≤ e j) (hg : DelayTests n g)
    (hinc : ∀ j ≤ n, |delayEnergy (r+j+1) t (g j) - delayEnergy (r+j) t (g j) -
      2*D*(∫ x, g j x ∂μ)| ≤ e j)
    (hloss : (∑ j ∈ range n, delayEnergy (r+j+1) t (g j - g (j+1))) ≤
      256 * V * energy r t)
    (hterminal : delayEnergy (r+n+1) t (g n) ≤ 6 * V * energy (r+1) t) :
    2*((n:ℝ)+1)*D*(∫ x, g n x ∂μ) ≤
      300 * V * energy (r+1) t + ∑ j ∈ range (N+1), e j := by
  have hb (j : ℕ) (hj : j ≤ n) (x : ℝ) : ‖g j x‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (hg.bounds j hj x).1]
    exact (hg.bounds j hj x).2
  have hi (j : ℕ) (hj : j ≤ n) : Integrable (g j) μ :=
    Integrable.of_bound (hg.measurable j hj).aestronglyMeasurable 1
      (Eventually.of_forall (hb j hj))
  have hw (i j : ℕ) (hj : j ≤ n) : Integrable (fun x => g j x * Z i t x ^ 2) :=
    (integrable_Z_sq i t).bdd_mul (hg.measurable j hj).aestronglyMeasurable
      (Eventually.of_forall (hb j hj))
  have hs := delay_sum (Q := fun i j => delayEnergy i t (g j))
    (q := fun j => ∫ x, g j x ∂μ) (r := r) (n := n) hD
    (fun j hj => integral_mono (hi n le_rfl) (hi j hj) (hg.decreasing j hj)) hinc
  have hchange : (∑ j ∈ range n, (delayEnergy (r+j+1) t (g j) -
      delayEnergy (r+j+1) t (g (j+1)))) ≤ 256 * V * energy r t := by
    refine le_trans (le_of_eq (sum_congr rfl ?_)) hloss
    intro j hj
    have hj' := mem_range.mp hj
    unfold delayEnergy
    rw [← integral_sub (hw _ _ (by omega)) (hw _ _ (by omega))]
    simp only [Pi.sub_apply, sub_mul]
  have hinit : 0 ≤ delayEnergy r t (g 0) := by
    rw [hg.initial]
    exact integral_nonneg fun x => mul_nonneg zero_le_one (sq_nonneg _)
  have herr : (∑ j ∈ range (n+1), e j) ≤ ∑ j ∈ range (N+1), e j :=
    sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
      fun j hj _ => he j (Nat.le_of_lt_succ (mem_range.mp hj))
  have hv := zero_le_one.trans hV
  have hmono := mul_le_mul_of_nonneg_left (energy_le_succ r t) hv
  have hpos := mul_nonneg hv (zero_le_one.trans (energy_ge_one (r+1) t))
  linarith only [hs, hinit, hchange, hterminal, herr, hmono, hpos]

/-- Converting the error of size at most one into the stopping constant.
The unit lower bound for the short energy is essential when D is small. -/
theorem stopBudget_of_delay {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hD : 0 < D) (he : ∀ j ≤ N, 0 ≤ e j) (herr : (∑ j ∈ range (N+1), e j) ≤ 1)
    (h : ∀ n : ℕ, 0 < n → 2*n ≤ N → ∀ V : ℝ, 1 ≤ V →
      ∃ g : ℕ → ℝ → ℝ, DelayTests n g ∧
        hit t (2*n) ≤ 7/V + hit t n * (∫ x, g n x ∂μ) ∧
        (∀ j ≤ n, |delayEnergy (r+j+1) t (g j) - delayEnergy (r+j) t (g j) -
          2*D*(∫ x, g j x ∂μ)| ≤ e j) ∧
        (∑ j ∈ range n, delayEnergy (r+j+1) t (g j - g (j+1))) ≤
          256 * V * energy r t ∧
        delayEnergy (r+n+1) t (g n) ≤ 6 * V * energy (r+1) t) :
    stopBudget N t (1 + energy (r+1) t / D) := by
  have hE := energy_ge_one (r+1) t
  refine ⟨le_add_of_nonneg_right (div_nonneg (zero_le_one.trans hE) hD.le), ?_⟩
  intro n hn hnN V hV
  obtain ⟨g, hg, hcover, hinc, hloss, hterminal⟩ := h n hn hnN V hV
  refine ⟨∫ x, g n x ∂μ, integral_nonneg (fun x => (hg.bounds n le_rfl x).1), hcover, ?_⟩
  have hbound := delayed_energy_bound (by omega : n ≤ N) hD.le hV he hg hinc hloss hterminal
  have hv := zero_le_one.trans hV
  have hVE := mul_le_mul_of_nonneg_left hE hv
  apply (mul_le_mul_iff_left₀ hD).mp
  rw [mul_assoc (301 * V), add_mul, div_mul_cancel₀ _ hD.ne']
  linarith only [hbound, herr, hVE, hV, mul_nonneg hv hD.le]

end Favard
