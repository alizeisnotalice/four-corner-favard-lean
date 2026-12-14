import Favard.SpectralScale
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Exact rational envelopes for summing the frequency bands. Four successive
scales are grouped between 4^q and 4^(q+1); constants absorb the endpoints. -/
noncomputable section
open MeasureTheory Filter Finset Topology Set
namespace Favard

def bandDecay (l q : ℕ) : ℝ := (16:ℝ)^q * (3/8:ℝ)^(3*min q l) *
  (if q ≤ l then (1/256:ℝ)^(l-q) else (1/256:ℝ)^(q-l))

theorem bandDecay_below {q l : ℕ} (h : q ≤ l) :
    bandDecay l q = (27/32:ℝ)^l * (1/216:ℝ)^(l-q) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  simp only [bandDecay, min_eq_left h, if_pos h, Nat.add_sub_cancel_left, pow_add, pow_mul,
    ← mul_pow, fourier_gain_base]
  rw [mul_assoc, ← mul_pow]
  norm_num

theorem bandDecay_above {q l : ℕ} (h : l ≤ q) :
    bandDecay l q = (27/32:ℝ)^l * (1/16:ℝ)^(q-l) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  cases k with
  | zero =>
    simp only [Nat.add_zero,bandDecay,min_self,le_refl,ite_true,Nat.sub_self,pow_zero,mul_one,
      pow_mul,← mul_pow,fourier_gain_base]
  | succ k =>
    have hk : ¬l+(k+1) ≤ l := by omega
    rw [bandDecay, min_eq_right h, if_neg hk, Nat.add_sub_cancel_left, pow_add, pow_mul]
    rw [show (16:ℝ)^l * 16^(k+1) * ((3/8:ℝ)^3)^l * (1/256:ℝ)^(k+1) =
      (16^l*((3/8:ℝ)^3)^l) * (16^(k+1)*(1/256:ℝ)^(k+1)) by ring]
    rw [← mul_pow, ← mul_pow, fourier_gain_base]
    norm_num

private theorem geometric_half_partial (N : ℕ) :
    (∑ i ∈ range N, (1/2:ℝ)^i) ≤ 2 := by
  have h := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ)<1))
  exact (h.sum_le_tsum _ (fun i _ => by positivity)).trans_eq (by
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num)

theorem sum_bandDecay_le (l n : ℕ) :
    (∑ q ∈ range n, bandDecay l q) ≤ 4*(27/32:ℝ)^l := by
  have hn (q : ℕ) : 0 ≤ bandDecay l q := by unfold bandDecay; split <;> positivity
  have he := sum_le_sum_of_subset_of_nonneg (range_mono (show n ≤ l+n by omega)) (fun q _ _ => hn q)
  refine he.trans ?_
  rw [sum_range_add]
  have hlow : (∑ q ∈ range l, bandDecay l q) ≤ (27/32:ℝ)^l*2 := by
    calc
      _ ≤ ∑ q ∈ range l, (27/32:ℝ)^l * (1/2:ℝ)^(l-1-q) := by
        apply sum_le_sum
        intro q hq
        have hq' := mem_range.mp hq
        rw [bandDecay_below hq'.le]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/216)
          (by norm_num : (1/216:ℝ) ≤ 1/2) _).trans
          (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
      _ ≤ _ := by
        rw [← mul_sum, sum_range_reflect (fun i => (1/2:ℝ)^i)]
        exact mul_le_mul_of_nonneg_left (geometric_half_partial l) (by positivity)
  have hhigh : (∑ q ∈ range n, bandDecay l (l+q)) ≤ (27/32:ℝ)^l*2 := by
    calc
      _ ≤ ∑ q ∈ range n, (27/32:ℝ)^l * (1/2:ℝ)^q := by
        apply sum_le_sum
        intro q _
        rw [bandDecay_above (by omega : l ≤ l+q), Nat.add_sub_cancel_left]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/16)
          (by norm_num) _) (by positivity)
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (geometric_half_partial n) (by positivity)
  linarith only [hlow,hhigh]

theorem integral_bandDecay_bound {f : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (l : ℕ) (hi : IntegrableOn f (Ioi 1))
    (h : ∀ q : ℕ, (∫ s in (4:ℝ)^q..(4:ℝ)^(q+1), f s) ≤ C*bandDecay l q) :
    (∫ s in Ioi 1, f s) ≤ 4*C*(27/32:ℝ)^l := by
  have ht := intervalIntegral_tendsto_integral_Ioi 1 hi (tendsto_pow_atTop_atTop_of_one_lt
    (by norm_num : (1:ℝ)<4))
  apply le_of_tendsto ht (Eventually.of_forall fun n => ?_)
  have hI (q : ℕ) : IntervalIntegrable f volume ((4:ℝ)^q) ((4:ℝ)^(q+1)) := by
    have hp : 1 ≤ (4:ℝ)^q := one_le_pow₀ (by norm_num)
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by rw [pow_succ]; linarith)).mpr
      (hi.mono_set fun x hx => hp.trans_lt hx.1)
  have hs := intervalIntegral.sum_integral_adjacent_intervals (a := fun q : ℕ => (4:ℝ)^q)
    (n := n) (fun q _ => hI q)
  rw [pow_zero] at hs
  rw [← hs]
  exact (sum_le_sum (fun q _ => h q)).trans (by
    rw [← mul_sum, mul_assoc]
    linarith only [mul_le_mul_of_nonneg_left (sum_bandDecay_le l n) hC])

end Favard
