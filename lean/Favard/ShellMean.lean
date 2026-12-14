import Favard.Shell

/-! A uniform estimate on the middle shells gives convergence of capped means.
The two end intervals contain at most twice the rounded-up cutoff. -/

noncomputable section
open Filter Topology Finset
namespace Favard

private lemma capped_sum_bound {N : ℕ} {a B η δ : ℝ} {x : ℕ → ℝ}
    (ha : 0 ≤ a) (haB : a ≤ B) (hx : ∀ k, 0 ≤ x k) (hη : 0 ≤ η)
    (hsize : 1 ≤ δ * N)
    (hmid : ∀ k : ℕ, δ * N ≤ k → (k : ℝ) ≤ (1 - δ) * N → |x k - a| ≤ η) :
    |(∑ k ∈ range N, min (x k) B) - N * a| ≤ N * (η + 4 * δ * B) := by
  let m := ⌈δ * N⌉₊
  let ends := range m ∪ Ico (N - m) N
  have hm : δ * N ≤ (m : ℝ) := Nat.le_ceil _
  have hm' : (m : ℝ) ≤ 2 * (δ * N) := by
    have h : (m : ℝ) < δ * N + 1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  have hcard : ((range N).filter (· ∈ ends)).card ≤ m + m := by
    have hs : (range N).filter (· ∈ ends) ⊆ ends := fun _ hk => (mem_filter.mp hk).2
    refine (card_le_card hs).trans ((card_union_le _ _).trans ?_)
    rw [card_range, Nat.card_Ico]
    omega
  have hcard' : (((range N).filter (· ∈ ends)).card : ℝ) ≤ 4 * (δ * N) := by
    have hc : (((range N).filter (· ∈ ends)).card : ℝ) ≤ (m : ℝ) + m := by
      exact_mod_cast hcard
    linarith
  have hb : 0 ≤ B := ha.trans haB
  calc
    _ = |∑ k ∈ range N, (min (x k) B - a)| := by
      rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
    _ ≤ ∑ k ∈ range N, |min (x k) B - a| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ range N, (η + if k ∈ ends then B else 0) := by
      refine sum_le_sum ?_
      intro k hk
      by_cases he : k ∈ ends
      · rw [ite_eq_left he]
        have hlo := le_min (hx k) hb
        have hhi := min_le_right (x k) B
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      · rw [ite_eq_right he, add_zero]
        have hkN := mem_range.mp hk
        have hkm : m ≤ k := le_of_not_gt (fun h => he (mem_union_left _ (mem_range.mpr h)))
        have hkn : k + m ≤ N := by
          have : ¬ N - m ≤ k := fun h => he (mem_union_right _ (mem_Ico.mpr ⟨h, hkN⟩))
          omega
        have hkn' : (k : ℝ) + m ≤ N := by exact_mod_cast hkn
        have h := abs_le.mp (hmid k (hm.trans (by exact_mod_cast hkm)) (by linarith))
        rw [abs_le, le_sub_iff_add_le, sub_le_iff_le_add]
        exact ⟨le_min (by linarith [h.1]) (by linarith), (min_le_left _ _).trans (by linarith [h.2])⟩
    _ = N * η + (((range N).filter (· ∈ ends)).card : ℝ) * B := by
      rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, card_range, nsmul_eq_mul,
        nsmul_eq_mul]
    _ ≤ N * η + 4 * (δ * N) * B := by gcongr
    _ = _ := by ring

/-- Uniform convergence on each fixed interior fraction implies convergence
of the shell means capped at any level at least the interior limit. -/
theorem shell_mean (hi : shellInterior) (hp : ∀ n k, 0 ≤ shell n k) {B : ℝ}
    (hB : 9/4 * Real.log 2 ≤ B) :
    Tendsto (fun n : ℕ => (∑ k ∈ Finset.range (Nat.log 2 n), min (shell n k) B) /
      (Nat.log 2 n : ℝ)) atTop (𝓝 (9/4 * Real.log 2)) := by
  have ha : 0 < 9/4 * Real.log 2 := by positivity
  have hb := ha.trans_le hB
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  let δ := min (1/4 : ℝ) (ε / (8 * B))
  have hd : 0 < δ := by unfold δ; positivity
  have hd' : δ < 1/2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hbudget : δ * (8 * B) ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / δ)
  filter_upwards [hi (ε/3) (by positivity) δ hd hd', eventually_ge_atTop (2^M : ℕ)] with n hmid hn
  have hlog : (M : ℝ) ≤ Nat.log 2 n := by
    exact_mod_cast Nat.le_log_of_pow_le (by decide : 1 < 2) hn
  have hsize : 1 ≤ δ * (Nat.log 2 n : ℝ) := by
    rw [mul_comm]
    exact (div_le_iff₀ hd).mp (hM.le.trans hlog)
  have hpos : 0 < (Nat.log 2 n : ℝ) := (div_pos one_pos hd).trans_le (hM.le.trans hlog)
  rw [Real.dist_eq, div_sub' hpos.ne', abs_div, abs_of_pos hpos, div_lt_iff₀ hpos]
  have hsum := capped_sum_bound ha.le hB (hp n) (by positivity : 0 ≤ ε/3) hsize hmid
  refine hsum.trans_lt ?_
  rw [mul_comm ε]
  exact mul_lt_mul_of_pos_left (by linarith) hpos

end Favard
