import Favard.BalancedHistoryRuns

/-! The two crossing estimates bound an opposing run through all later lengths. -/
noncomputable section
namespace Favard

/-- A single increasing line and the short or long decaying increment
envelope give the stated cap, with constants uniform over run lengths. -/
theorem balancedUpperCut {F : ℕ → ℝ} {a v d nu beta cut cap A C w : ℝ} {b m : ℕ} {long : Bool}
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hw : 0 ≤ w) (hv : 0 ≤ v) (hcut : 0 ≤ cut)
    (hnu : 0 ≤ nu) (hd : nu < d) (hm : beta*w ≤ m) (hmode : b ≤ m ∨ long = true)
    (hcap : a+v*cut ≤ cap)
    (hshort : 1/2-d*cut ≤ cap)
    (hlong : long = true → (1-(d+nu)*beta-(d-nu)*cut)/2 ≤ cap)
    (hline : ∀ k ≤ b, F k ≤ A*Real.exp (a*w+v*k))
    (hinc : ∀ k < b, |F (k+1)-F k| ≤ C*Real.exp
      (if k ≤ m then w/2-d*k else (w-(d+nu)*m-(d-nu)*k)/2)) :
    F b ≤ (A*Real.exp v+C/(1-Real.exp (-(d-nu)/2)))*Real.exp (cap*w) := by
  let K := ⌈cut*w⌉₊
  let r := Real.exp (-(d-nu)/2)
  have hK : cut*w ≤ K := Nat.le_ceil _
  have hK' : (K:ℝ) ≤ cut*w+1 := (Nat.ceil_lt_add_one (mul_nonneg hcut hw)).le
  have hr : 0 ≤ r := (Real.exp_pos _).le
  have hr' : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hrC : 0 ≤ C/(1-r) := div_nonneg hC (sub_nonneg.mpr hr'.le)
  have hpre {k : ℕ} (hkb : k ≤ b) (hkK : k ≤ K) :
      F k ≤ (A*Real.exp v)*Real.exp (cap*w) := by
    apply (hline k hkb).trans
    rw [mul_assoc A,← Real.exp_add]
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hA
    have hk := mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr hkK).trans hK') hv
    have hc := mul_le_mul_of_nonneg_right hcap hw
    linarith only [hk,hc]
  by_cases hKb : K ≤ b
  · have hstep (j : ℕ) (hj : j < b-K) :
        |F (K+j+1)-F (K+j)| ≤ (C*Real.exp (cap*w))*r^j := by
      have h := hinc (K+j) (by omega)
      apply h.trans
      dsimp only [r]
      rw [mul_assoc C,← Real.exp_nat_mul,← Real.exp_add]
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC
      split_ifs with hjm
      · have h₁ := mul_le_mul_of_nonneg_right hshort hw
        have h₂ := mul_le_mul_of_nonneg_left hK (show 0 ≤ d by linarith)
        have h₃ := mul_le_mul_of_nonneg_right (show (d-nu)/2 ≤ d by linarith)
          (Nat.cast_nonneg (α:=ℝ) j)
        push_cast
        linarith only [h₁,h₂,h₃]
      · have hmode' : long = true := hmode.resolve_left (by omega)
        have h₁ := mul_le_mul_of_nonneg_right (hlong hmode') hw
        have h₂ := mul_le_mul_of_nonneg_left hK (show 0 ≤ d-nu by linarith)
        have h₃ := mul_le_mul_of_nonneg_left hm (show 0 ≤ d+nu by linarith)
        push_cast
        linarith only [h₁,h₂,h₃]
    have ht := balancedHistory_short_cut hr hr' (mul_nonneg hC (Real.exp_pos _).le) hKb hstep
    have hKbound := hpre hKb le_rfl
    change F b ≤ (A*Real.exp v+C/(1-r))*Real.exp (cap*w)
    rw [add_mul]
    have he : C*Real.exp (cap*w)/(1-r) = C/(1-r)*Real.exp (cap*w) := by ring
    rw [he] at ht
    linarith only [(abs_le.mp ht).2,hKbound]
  · exact (hpre le_rfl (le_of_not_ge hKb)).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right hrC) (Real.exp_pos _).le)

end Favard
