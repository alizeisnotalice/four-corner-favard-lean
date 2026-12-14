import Favard.Basic

open Filter Topology

namespace Favard

/-- A sequence with a positive limit and positive values from index `m` onward
has uniform positive lower and finite upper bounds on those indices. -/
theorem exists_bounds_of_tendsto_pos {f : ℕ → ℝ} {L : ℝ} {m : ℕ}
    (hlim : Tendsto f atTop (𝓝 L)) (hL : 0 < L)
    (hpos : ∀ n : ℕ, m ≤ n → 0 < f n) :
    ∃ c C : ℝ, 0 < c ∧ c < C ∧ ∀ n : ℕ, m ≤ n → c ≤ f n ∧ f n ≤ C := by
  have htail : ∀ᶠ n in atTop, L / 2 < f n ∧ f n < 2 * L :=
    (hlim.eventually_const_lt (by linarith)).and (hlim.eventually_lt_const (by linarith))
  obtain ⟨N, hN⟩ := eventually_atTop.mp htail
  let initial := Finset.Icc m (max m N)
  have hinitial : initial.Nonempty := ⟨m, Finset.mem_Icc.mpr ⟨le_rfl, le_max_left _ _⟩⟩
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image initial f hinitial
  obtain ⟨j, _, hmax⟩ := Finset.exists_max_image initial f hinitial
  have hi' : m ≤ i := (Finset.mem_Icc.mp hi).1
  refine ⟨min (L / 2) (f i), max (2 * L) (f j), lt_min (by linarith) (hpos i hi'), ?_, ?_⟩
  · exact (min_le_left _ _).trans_lt ((show L / 2 < 2 * L by linarith).trans_le
      (le_max_left _ _))
  · intro n hmn
    by_cases hn : n ≤ max m N
    · have hmem : n ∈ initial := Finset.mem_Icc.mpr ⟨hmn, hn⟩
      exact ⟨(min_le_right _ _).trans (hmin n hmem), (hmax n hmem).trans (le_max_right _ _)⟩
    · have hNn : N ≤ n := (le_max_right m N).trans (le_of_not_ge hn)
      exact ⟨(min_le_left _ _).trans (hN n hNn).1.le,
        (hN n hNn).2.le.trans (le_max_left _ _)⟩

theorem order_of_limit (hlim : LimitStatement) (hc : 0 < coefficient)
    (hpos : ∀ n : ℕ, 2 ≤ n → 0 < favardLength n) : OrderStatement := by
  have hparams (n : ℕ) (hn : 2 ≤ n) : 0 < (n : ℝ) ∧ 0 < Real.log (n : ℝ) := by
    have hn' : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    exact ⟨zero_lt_one.trans hn', Real.log_pos hn'⟩
  have hnormalized (n : ℕ) (hn : 2 ≤ n) : 0 < (n : ℝ) * favardLength n / Real.log n :=
    div_pos (mul_pos (hparams n hn).1 (hpos n hn)) (hparams n hn).2
  obtain ⟨c, C, hc', hcC, hbounds⟩ := exists_bounds_of_tendsto_pos hlim hc hnormalized
  refine ⟨c, C, hc', hcC, ?_⟩
  intro n hn
  obtain ⟨hnpos, hlogpos⟩ := hparams n hn
  obtain ⟨hlower, hupper⟩ := hbounds n hn
  exact ⟨(div_le_iff₀' hnpos).mpr ((le_div_iff₀ hlogpos).mp hlower),
    (le_div_iff₀' hnpos).mpr ((div_le_iff₀ hlogpos).mp hupper)⟩

end Favard
