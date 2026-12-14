import Favard.CorrelatedPlanarMultiplier
import Favard.BandDecay

/-! Frequency-shell summation for a stationary correlated law. -/
noncomputable section
open MeasureTheory Set Finset Filter Topology
namespace Favard.CorrelatedPlanar

set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false

def shellWeight (e : Bool) (c : ℝ) (n q : ℕ) : ℝ :=
  if q ≤ n then ((4:ℝ)^n)^(1+freqOrder e)*c^n * (1/2:ℝ)^(n-q)
  else ((4:ℝ)^n)^(1+freqOrder e)*c^n * (1/2:ℝ)^(q-n)

theorem shellWeight_nonneg (e : Bool) {c : ℝ} (hc : 0 ≤ c) (n q : ℕ) :
    0 ≤ shellWeight e c n q := by unfold shellWeight; split <;> positivity

private theorem partial_half (N : ℕ) :
    (∑ j ∈ range N, (1/2:ℝ)^j) ≤ 2 := by
  have h := summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1:ℝ)/2<1)
  exact (h.sum_le_tsum _ (fun j _ => by positivity)).trans_eq (by
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num)

theorem sum_shellWeight_le (e : Bool) {c : ℝ} (hc : 0 ≤ c) (n N : ℕ) :
    (∑ q ∈ range N, shellWeight e c n q) ≤
      4*((4:ℝ)^n)^(1+freqOrder e)*c^n := by
  let V := ((4:ℝ)^n)^(1+freqOrder e)*c^n
  have hv : 0 ≤ V := by positivity
  have hl := sum_le_sum_of_subset_of_nonneg (range_mono (show N ≤ n+N by omega))
    (fun q _ _ => shellWeight_nonneg e hc n q)
  refine hl.trans ?_
  rw [sum_range_add]
  have hlow : (∑ q ∈ range n, shellWeight e c n q) ≤ V*2 := by
    calc
      _ ≤ ∑ q ∈ range n, V*(1/2:ℝ)^(n-1-q) := by
        refine sum_le_sum fun q hq => ?_
        have hh := mem_range.mp hq
        rw [shellWeight,if_pos hh.le]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) hv
      _ ≤ _ := by
        rw [← mul_sum,sum_range_reflect (fun i => (1/2:ℝ)^i)]
        exact mul_le_mul_of_nonneg_left (partial_half n) hv
  have hhigh : (∑ q ∈ range N, shellWeight e c n (n+q)) ≤ V*2 := by
    have he (q : ℕ) : shellWeight e c n (n+q) = V*(1/2:ℝ)^q := by
      cases q with
      | zero => simp [shellWeight,V]
      | succ q => simp [shellWeight,V,show ¬n+(q+1) ≤ n by omega]
    simp_rw [he]
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (partial_half N) hv
  rw [show 4*((4:ℝ)^n)^(1+freqOrder e)*c^n = 4*V by dsimp [V]; ring]
  linarith only [hlow,hhigh]

theorem shell_low_le (e : Bool) {c : ℝ} (hc : (1/9:ℝ) ≤ c) {q n : ℕ} (h : q ≤ n) :
    ((4:ℝ)^q)^(1+freqOrder e)*(c^q)*(((4:ℝ)^q/(4:ℝ)^n)^2) ≤ shellWeight e c n q := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  have hp : 0 ≤ c := by linarith
  have ht : (0:ℝ) < (4:ℝ)^q := by positivity
  rw [shellWeight,if_pos h,Nat.add_sub_cancel_left,pow_add (4:ℝ),pow_add c,
    div_mul_eq_div_div,div_self ht.ne',mul_pow,div_pow,one_pow]
  have hbase : (1/16:ℝ) ≤ (4:ℝ)^(1+freqOrder e)*c*(1/2) := by
    cases e <;> norm_num [freqOrder] <;> linarith only [hc]
  have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/16) hbase k
  rw [mul_pow,mul_pow] at hh
  have hi : (((4:ℝ)^k)^2)⁻¹ = (1/16:ℝ)^k := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, ← inv_pow]
    norm_num
  rw [one_div, hi, show ((4:ℝ)^k)^(1+freqOrder e) = ((4:ℝ)^(1+freqOrder e))^k by
    rw [← pow_mul,Nat.mul_comm,pow_mul]]
  have hh' := mul_le_mul_of_nonneg_left hh
    (show 0 ≤ ((4:ℝ)^q)^(1+freqOrder e)*c^q by positivity)
  linarith only [hh']

theorem shell_high_le (e : Bool) {c : ℝ} (hc : 0 ≤ c) {q n : ℕ} (h : n < q) :
    ((4:ℝ)^q)^(1+freqOrder e)*(c^n)*(((4:ℝ)^n/(4:ℝ)^q)^4) ≤ shellWeight e c n q := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h.le
  rw [shellWeight,if_neg (show ¬ n+k ≤ n by omega),Nat.add_sub_cancel_left,pow_add (4:ℝ),
    div_mul_eq_div_div,div_self (by positivity),mul_pow,div_pow,one_pow]
  have he : ((4:ℝ)^k)^(1+freqOrder e) * (((4:ℝ)^k)^4)⁻¹ =
      ((4:ℝ)^(1+freqOrder e)*(4^4)⁻¹)^k := by
    rw [mul_pow,inv_pow,← pow_mul, ← pow_mul,
      Nat.mul_comm k (1+freqOrder e), Nat.mul_comm k 4, pow_mul, pow_mul]
  have hb : 0 ≤ (4:ℝ)^(1+freqOrder e)*(4^4)⁻¹ := by positivity
  have hu : (4:ℝ)^(1+freqOrder e)*(4^4)⁻¹ ≤ 1/2 := by cases e <;> norm_num [freqOrder]
  have hf := pow_le_pow_left₀ hb hu k
  rw [← he] at hf
  have hh := mul_le_mul_of_nonneg_left hf
    (show 0 ≤ ((4:ℝ)^n)^(1+freqOrder e)*c^n by positivity)
  rw [one_div]
  linarith only [hh]

theorem integral_shellWeight_bound {f : ℝ → ℝ} {K c : ℝ} (hK : 0 ≤ K) (hc : 0 ≤ c)
    (e : Bool) (n : ℕ) (hi : IntegrableOn f (Ioi 1))
    (h : ∀ q : ℕ, (∫ s in (4:ℝ)^q..(4:ℝ)^(q+1), f s) ≤ K*shellWeight e c n q) :
    (∫ s in Ioi 1, f s) ≤ 4*K*((4:ℝ)^n)^(1+freqOrder e)*c^n := by
  have ht := intervalIntegral_tendsto_integral_Ioi 1 hi (tendsto_pow_atTop_atTop_of_one_lt
    (by norm_num : (1:ℝ)<4))
  apply le_of_tendsto ht (Eventually.of_forall fun N => ?_)
  have hI (q : ℕ) : IntervalIntegrable f volume ((4:ℝ)^q) ((4:ℝ)^(q+1)) := by
    have hp : 1 ≤ (4:ℝ)^q := one_le_pow₀ (by norm_num)
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by rw [pow_succ]; linarith)).mpr
      (hi.mono_set fun x hx => hp.trans_lt hx.1)
  have hs := intervalIntegral.sum_integral_adjacent_intervals (a := fun q : ℕ => (4:ℝ)^q)
    (n := N) (fun q _ => hI q)
  rw [pow_zero] at hs
  rw [← hs]
  exact (sum_le_sum (fun q _ => h q)).trans (by
    rw [← mul_sum]
    linarith only [mul_le_mul_of_nonneg_left (sum_shellWeight_le e hc n N) hK])

end Favard.CorrelatedPlanar
