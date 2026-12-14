import Favard.ExteriorSummability

/-! Exact multiplier checks for the smoothed reciprocal argument on the second and third gaps. -/
noncomputable section
open Finset
namespace Favard

abbrev refinedP : ℝ := 17/8
abbrev refinedRho : ℝ := 1191/1000
abbrev refinedTau : ℝ := 4*(847/2500)^2
abbrev refinedH : ℝ := 3/11
abbrev refinedA : ℝ := 8/99
abbrev refinedB : ℝ := 2/11
abbrev refinedR : ℝ := 9/8

theorem refined_exponents :
    (refinedP-1)/(refinedP+2)=refinedH ∧ refinedP*(1-refinedH)=1+2*refinedH ∧
    (1-1/3)*refinedH=refinedB ∧ (refinedB-refinedH/3)/(refinedP-1)=refinedA ∧
    refinedH/3/refinedA=refinedR ∧ refinedH/3-21/20*refinedA=1/165 := by
  norm_num [refinedP,refinedH,refinedA,refinedB,refinedR]

def refinedK1 : ℝ := refinedTau^refinedB * refinedRho^(1-refinedH) *
  max (refinedRho^refinedA) ((3/2:ℝ)^(1/165:ℝ))
def refinedK2 : ℝ := (9/16:ℝ)^refinedH * refinedRho^(1-refinedH)

private theorem log_le_neg_of_mul {K x c : ℝ} (hK : 0 < K) (hc : Real.exp x ≤ c)
    (hb : K*c ≤ 1) : Real.log K ≤ -x := by
  have h := (mul_le_mul_of_nonneg_left hc hK.le).trans hb
  apply (Real.log_le_iff_le_exp hK).mpr
  rw [Real.exp_neg,← one_div]; exact (le_div_iff₀ (Real.exp_pos x)).mpr h

/- The decimal log upper bounds in delayed-coordinate, established by rational integer powers
and exponential Taylor bounds. -/
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1200000 in
theorem refined_multiplier_logs :
    Real.log refinedK1 ≤ -(27949/100000000:ℝ) ∧
    Real.log refinedK2 ≤ -(297951/10000000:ℝ) := by
  let x : ℝ := 27949/100000000
  let y : ℝ := 297951/10000000
  let c : ℝ := 100027953/100000000
  let e : ℝ := 103024341545/100000000000
  have hc : Real.exp x ≤ c := by
    apply (Real.exp_bound' (n:=5) (by norm_num [x]) (by norm_num [x]) (by decide)).trans
    norm_num [x,c,Finset.sum_range_succ,Nat.factorial]
  have he : Real.exp y ≤ e := by
    apply (Real.exp_bound' (n:=7) (by norm_num [y]) (by norm_num [y]) (by decide)).trans
    norm_num [y,e,Finset.sum_range_succ,Nat.factorial]
  have h1 : 0 < refinedK1 := by unfold refinedK1; positivity
  have h2 : 0 < refinedK2 := by unfold refinedK2; positivity
  refine ⟨log_le_neg_of_mul h1 hc ?_,log_le_neg_of_mul h2 he ?_⟩
  · unfold refinedK1
    rw [mul_max_of_nonneg _ _ (by positivity),max_mul_of_nonneg _ _ (by norm_num [c])]
    apply max_le
    · apply le_of_pow_le_pow_left₀ (n:=99) (by decide) zero_le_one
      simp only [mul_pow,one_pow,← Real.rpow_mul_natCast (by norm_num : 0≤refinedTau),
        ← Real.rpow_mul_natCast (by norm_num : 0≤refinedRho)]
      norm_num [refinedTau,refinedRho,refinedH,refinedA,refinedB,c]
    · apply le_of_pow_le_pow_left₀ (n:=165) (by decide) zero_le_one
      simp only [mul_pow,one_pow,← Real.rpow_mul_natCast (by norm_num : 0≤refinedTau),
        ← Real.rpow_mul_natCast (by norm_num : 0≤refinedRho),← Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤3/2)]
      norm_num [refinedTau,refinedRho,refinedH,refinedB,c]
  · apply le_of_pow_le_pow_left₀ (n:=11) (by decide) zero_le_one
    unfold refinedK2
    simp only [mul_pow,one_pow,← Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤9/16),
      ← Real.rpow_mul_natCast (by norm_num : 0≤refinedRho)]
    norm_num [refinedH,refinedRho,e]

theorem refined_multiplier_mem :
    0 < max refinedK1 refinedK2 ∧ max refinedK1 refinedK2 < 1 := by
  have h1 : 0 < refinedK1 := by unfold refinedK1; positivity
  have h2 : 0 < refinedK2 := by unfold refinedK2; positivity
  exact ⟨h1.trans_le (le_max_left _ _),max_lt ((Real.log_neg_iff h1).mp (refined_multiplier_logs.1.trans_lt (by norm_num)))
    ((Real.log_neg_iff h2).mp (refined_multiplier_logs.2.trans_lt (by norm_num)))⟩

end Favard
