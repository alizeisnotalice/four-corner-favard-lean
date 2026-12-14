import Favard.GoodSlopes
import Favard.ReciprocalIntegral

/-! The local exterior upper estimate in the reciprocal-variation criterion.
The criterion is sufficient. Its summability need not follow from positivity. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace Favard

theorem exterior_from_reciprocal {n j : ℕ} (hn : 0 < n) {a b : ℝ}
    (ha : 1/2 < a) (hab : a ≤ b) (hb : b ≤ 1) {D e : ℝ → ℝ}
    (hmD : AEMeasurable D (volume.restrict (Ioc a b)))
    (hD : ∀ᵐ t ∂volume.restrict (Ioc a b),
      Tendsto (fun k => energyIncrement k t) atTop (𝓝 (D t)))
    (hs : Summable fun k : ℕ => ∫ t in a..b, recipCost t k)
    (hei : IntervalIntegrable e volume a b)
    (hg : ∀ᵐ t ∂volume.restrict (Ioc a b), 0 ≤ e t ∧
      (e t ≤ 1 → stopBudget n t (1 + energy j t / D t))) :
    (n:ℝ)*(∫ t in a..b, slopeLength n t) ≤
      114688*((1+2*j)*(b-a) + (∫ t in a..b, 1 / tilt t) + ∑' k, ∫ t in a..b, recipCost t k)
      + 2*n*(∫ t in a..b, e t) := by
  obtain ⟨hp, h⟩ := integral_energy_ratio_limit ha hab hb hmD hD hs
  obtain ⟨hi, hj⟩ := h j
  have hH := (intervalIntegrable_const (c := (1:ℝ))).add hi
  have hB := integrate_stopping_error hn (by linarith : 0 ≤ a) hab hb hH.1 hei.1 (by
    filter_upwards [hp, hg] with t ht he
    refine ⟨?_, he⟩
    exact add_nonneg zero_le_one (div_nonneg (zero_le_one.trans (energy_ge_one j t)) ht.le))
  rw [intervalIntegral.integral_add intervalIntegrable_const hi, intervalIntegral.integral_const,
    smul_eq_mul, mul_one] at hB
  linarith only [hB, hj]

/-- A loose explicit bound for the logarithmic delay chosen with A = 2. -/
def delayDepth (n : ℕ) : ℕ := ⌈960 * Real.log (2+n) / Real.log 4⌉₊

theorem delayDepth_bound {n : ℕ} (hn : 2 ≤ n) :
    (delayDepth n + 1 : ℝ) ≤ (1920/Real.log 4 + 2/Real.log 2)*Real.log n := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h₄ : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hnlog := Real.log_le_log (by norm_num : (0:ℝ) < 2) hn'
  have hlog : Real.log (2+(n:ℝ)) ≤ 2*Real.log n := by
    calc
      _ ≤ Real.log ((n:ℝ)*(n:ℝ)) := Real.log_le_log (by positivity) (by nlinarith)
      _ = _ := by rw [Real.log_mul (by positivity) (by positivity)]; ring
  have hceil := Nat.ceil_lt_add_one
    (div_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 960)
      (Real.log_nonneg (by linarith : (1:ℝ) ≤ 2+n))) h₄.le)
  have hmain := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog
    (by norm_num : (0:ℝ) ≤ 960)) h₄.le
  have hconst : 2 ≤ (2 / Real.log 2) * Real.log n := by
    have he : 2 = (2 / Real.log 2) * Real.log 2 := by field_simp
    exact he.le.trans (mul_le_mul_of_nonneg_left hnlog (by positivity))
  rw [show (960:ℝ)*(2*Real.log n) = 1920*Real.log n by ring] at hmain
  unfold delayDepth
  rw [add_mul, div_mul_eq_mul_div (1920:ℝ)]
  linarith only [hceil.le, hmain, hconst]

end Favard
