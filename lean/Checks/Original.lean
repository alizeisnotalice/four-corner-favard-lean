import Favard.Results

/-! End-to-end test using a separate recursion and the positive-exponent series. -/
noncomputable section
open Set Filter Topology MeasureTheory
namespace OriginalProblem

def C : ℕ → Set ℝ
  | 0 => Icc 0 1
  | n + 1 => (fun x => x / 4) '' C n ∪ (fun x => x / 4 + 3 / 4) '' C n

def F (n : ℕ) : ℝ :=
  (∫ θ in (0 : ℝ)..Real.pi,
    volume.real ((fun p : ℝ × ℝ => p.1 * Real.cos θ + p.2 * Real.sin θ) '' (C n ×ˢ C n))) /
    Real.pi

def K : ℝ :=
  18 / Real.pi * ∑' l : ℕ, (1 / 8 : ℝ) ^ l / (1 + (1 / 16 : ℝ) ^ l / 4) ^ ((3 : ℝ) / 2)

theorem cantor_eq (n : ℕ) : C n = Favard.cantor n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [C, Favard.cantor, ih]
    simp only [add_div]

theorem mean_eq (n : ℕ) : F n = Favard.favardLength n := by
  unfold F Favard.favardLength Favard.angleLength Favard.projLength Favard.projected Favard.squares
  simp only [cantor_eq, mul_comm]

theorem coefficient_eq : K = Favard.coefficient :=
  Favard.coefficient_eq_paper_series.symm

theorem original_results :
    (∃ c C' : ℝ, 0 < c ∧ c < C' ∧ ∀ n : ℕ, 2 ≤ n →
      c * Real.log n / n ≤ F n ∧ F n ≤ C' * Real.log n / n) ∧
    Tendsto (fun n : ℕ => n * F n / Real.log n) atTop (𝓝 K) ∧
    Asymptotics.IsEquivalent atTop F (fun n : ℕ => K * Real.log n / n) := by
  rw [show F = Favard.favardLength from funext mean_eq, coefficient_eq]
  exact ⟨Favard.favard_order, Favard.favard_limit, Favard.favard_asymptotic⟩

#print axioms original_results
end OriginalProblem
