import Favard.BlockLaplaceLaw

/-! Taylor remainders and removal of the delay at one truncation threshold. -/
noncomputable section
open MeasureTheory Set Finset Filter Topology
namespace Favard

/-- A Taylor remainder for signed steps, including large downward jumps.
Both endpoints must carry nonnegative multiplicity. -/
theorem blockLaplace_taylor_scalar {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    let z := t-s
    |(1-Real.exp (-t))-(1-Real.exp (-s))-z*Real.exp (-s)+z^2/2*Real.exp (-s)|
      ≤ 3*z^2*min 1 |z| := by
  let z := t-s
  let e := Real.exp (-s)
  let f := Real.exp (-t)
  have he := (Real.exp_pos (-s)).le
  have he' : e ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs)
  have hf := (Real.exp_pos (-t)).le
  have hf' : f ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
  change |(1-f)-(1-e)-z*e+z^2/2*e| ≤ _
  by_cases hz : |z| ≤ 1
  · rw [min_eq_right hz]
    have hfexp : f = e*Real.exp (-z) := by dsimp [f,e,z]; rw [← Real.exp_add]; congr 1; ring
    have hp := Real.exp_bound (x := -z) (by simpa using hz) (n := 3) (by decide)
    simp only [abs_neg] at hp
    norm_num [sum_range_succ,Nat.factorial] at hp
    have hp' : |Real.exp (-z) - (1-z+z^2/2)| ≤ |z|^3 := by
      convert hp.trans (show |z|^3*(2/9:ℝ) ≤ |z|^3 by nlinarith [show 0 ≤ |z|^3 by positivity]) using 2
    rw [hfexp,show (1-e*Real.exp (-z))-(1-e)-z*e+z^2/2*e =
      -(Real.exp (-z)-(1-z+z^2/2))*e by ring,abs_mul,abs_neg,abs_of_nonneg he]
    calc
      _ ≤ |z|^3*1 := mul_le_mul hp' he' he (by positivity)
      _ ≤ _ := by rw [pow_succ, sq_abs]; nlinarith [mul_nonneg (sq_nonneg z) (abs_nonneg z)]
  · rw [min_eq_left (le_of_not_ge hz)]
    have hz₁ : 1 ≤ |z| := le_of_not_ge hz
    have hz₂ : |z| ≤ z^2 := by
      have hh := mul_le_mul_of_nonneg_left hz₁ (abs_nonneg z)
      rwa [mul_one,← sq,sq_abs] at hh
    have hdiff : |(1-f)-(1-e)| ≤ 1 := by
      rw [abs_le]; dsimp [e,f] at *; constructor <;> linarith
    have hl : |z*e| ≤ |z| := by rw [abs_mul,abs_of_nonneg he]; exact mul_le_of_le_one_right (abs_nonneg _) he'
    have hq : |z^2/2*e| ≤ z^2/2 := by
      rw [abs_of_nonneg (mul_nonneg (by positivity) he)]
      exact mul_le_of_le_one_right (by positivity) he'
    have h := abs_add_le ((1-f)-(1-e)-z*e) (z^2/2*e)
    have h' := abs_sub ((1-f)-(1-e)) (z*e)
    linarith

private theorem exp_neg_lip_one {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    Real.exp (-s) - Real.exp (-t) ≤ t-s := by
  have he := Real.exp_pos (-s)
  have h : Real.exp (-t) = Real.exp (-s)*Real.exp (-(t-s)) := by
    rw [← Real.exp_add]; congr 1; ring
  have h₁ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(t-s))) he.le
  have h₂ := mul_le_of_le_one_right (sub_nonneg.mpr hst) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs))
  rw [h]
  nlinarith only [h₁,h₂]

theorem block_exp_neg_lip {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    |Real.exp (-s)-Real.exp (-t)| ≤ |s-t| := by
  rcases le_total s t with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg h))),
      abs_of_nonpos (sub_nonpos.mpr h)]
    linarith [exp_neg_lip_one hs h]
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg h))),
      abs_of_nonneg (sub_nonneg.mpr h)]
    exact exp_neg_lip_one ht h

/-- One threshold suffices for both the jump and the delay. When the delay
exceeds the threshold but the jump does not, the delay square pays the cost. -/
theorem blockLaplace_delay_weight {x x₀ u q T : ℝ} (hx : 0 ≤ x) (hx₀ : 0 ≤ x₀)
    (hq : 0 ≤ q) (hT : 0 ≤ T) :
    u^2*|Real.exp (-q*x)-Real.exp (-q*x₀)| ≤ q*T*u^2 +
      (if T < |u| then u^2 else 0) + (x-x₀)^2 := by
  have hle : |Real.exp (-q*x)-Real.exp (-q*x₀)| ≤ 1 := by
    rw [abs_le]
    have h₁ := Real.exp_le_one_iff.mpr (neg_mul q x ▸ neg_nonpos.mpr (mul_nonneg hq hx))
    have h₂ := Real.exp_le_one_iff.mpr (neg_mul q x₀ ▸ neg_nonpos.mpr (mul_nonneg hq hx₀))
    constructor <;> linarith [Real.exp_pos (-q*x),Real.exp_pos (-q*x₀)]
  have htriv := mul_le_of_le_one_right (sq_nonneg u) hle
  have hqt : 0 ≤ q*T*u^2 := mul_nonneg (mul_nonneg hq hT) (sq_nonneg u)
  split_ifs with h
  · linarith [sq_nonneg (x-x₀)]
  · by_cases hc : |x-x₀| ≤ T
    · have hh := block_exp_neg_lip (mul_nonneg hq hx) (mul_nonneg hq hx₀)
      rw [← neg_mul,← neg_mul,← mul_sub,abs_mul,abs_of_nonneg hq] at hh
      have ht := hh.trans (mul_le_mul_of_nonneg_left hc hq)
      nlinarith only [mul_le_mul_of_nonneg_left ht (sq_nonneg u),sq_nonneg (x-x₀)]
    · have hlt := (le_of_not_gt h).trans (le_of_not_ge hc)
      have hsq := pow_le_pow_left₀ (abs_nonneg u) hlt 2
      simp only [sq_abs] at hsq
      linarith

end Favard
