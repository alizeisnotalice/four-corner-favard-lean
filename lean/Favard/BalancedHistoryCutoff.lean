import Favard.BalancedHistoryRuns

/-! Short and long cutoffs with the exact real exponent and the one rounding loss. -/
noncomputable section
open Finset
namespace Favard

/-- Direct decay of an absolute-increment tail after the paper's short cutoff. -/
theorem balancedShortCut_exp {F : ℕ → ℝ} {d C S w : ℝ} {K b : ℕ}
    (hd : 0 < d) (hC : 0 ≤ C) (hKb : K ≤ b) (hK : (1/2+S)*w ≤ d*(K:ℝ))
    (hinc : ∀ k, K ≤ k → k < b → |F (k+1)-F k| ≤ C*Real.exp (w/2-d*k)) :
    |F b-F K| ≤ (C/(1-Real.exp (-d)))*Real.exp (-S*w) := by
  let r := Real.exp (-d)
  have hr : 0 ≤ r := (Real.exp_pos _).le
  have hr₁ : r < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hd)
  have hA : 0 ≤ C*Real.exp (-S*w) := mul_nonneg hC (Real.exp_pos _).le
  have hstep (j : ℕ) (hj : j < b-K) :
      |F (K+j+1)-F (K+j)| ≤ (C*Real.exp (-S*w))*r^j := by
    have h := hinc (K+j) (by omega) (by omega)
    apply h.trans
    dsimp [r]
    rw [mul_assoc C, ← Real.exp_nat_mul, ← Real.exp_add]
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC
    push_cast
    linarith only [hK]
  exact (balancedHistory_short_cut hr hr₁ hA hKb hstep).trans_eq (by dsimp [r]; ring)

/-- Before the cutoff a strict exponent margin pays for the entire
absolute-increment error, expressed without a depth-dependent constant. -/
theorem balancedShortCut_propagate {F : ℕ → ℝ} {d C S s A w : ℝ} {K b : ℕ}
    (hd : 0 < d) (hC : 0 ≤ C) (hKb : K ≤ b) (hK : (1/2+S)*w ≤ d*(K:ℝ))
    (hlow : A*Real.exp (-s*w) ≤ F K)
    (hmargin : 1+C/(1-Real.exp (-d)) ≤ A*Real.exp ((S-s)*w))
    (hinc : ∀ k, K ≤ k → k < b → |F (k+1)-F k| ≤ C*Real.exp (w/2-d*k)) :
    Real.exp (-S*w) ≤ F b := by
  have ht := balancedShortCut_exp hd hC hKb hK hinc
  have hm := mul_le_mul_of_nonneg_right hmargin (Real.exp_pos (-S*w)).le
  rw [mul_assoc A,← Real.exp_add,show (S-s)*w+-S*w = -s*w by ring] at hm
  rw [add_mul,one_mul] at hm
  linarith only [hm, hlow,(abs_le.mp ht).1]

/-- The moved prefix's short run gains one half of each further digit after
the long cutoff. The floor loses at most one half digit. -/
theorem balanced_long_reblocked_floor {m K j : ℕ} {b beta eps w B : ℝ}
    (hw : 0 ≤ w) (heps : 0 ≤ eps) (hK : (B+eps)*w ≤ K)
    (hm : beta*w ≤ m) (hB : b ≤ B) (hB' : 2*b-beta ≤ B) :
    b*w+eps*w/2+(j:ℝ)/2-1/2 ≤
      (min (K+j) ((m+(K+j))/2) : ℕ) := by
  have hK₁ := mul_le_mul_of_nonneg_right hB hw
  have hK₂ := mul_le_mul_of_nonneg_right hB' hw
  have hε := mul_nonneg heps hw
  have hfloor : ((m:ℝ)+(K:ℝ)+(j:ℝ)-1)/2 ≤ (((m+(K+j))/2:ℕ):ℝ) := by
    have h : m+K+j ≤ 2*((m+(K+j))/2)+1 := by omega
    have hh : (m:ℝ)+(K:ℝ)+(j:ℝ) ≤ 2*(((m+(K+j))/2:ℕ):ℝ)+1 := by exact_mod_cast h
    linarith
  rw [Nat.cast_min,le_min_iff]
  push_cast
  have hj : (0:ℝ) ≤ j := Nat.cast_nonneg _
  constructor <;> nlinarith only [hK₁,hK₂,hε,hK,hm,hfloor,hj]

/-- The relative errors beyond the long cutoff have total mass at most one
fourth when the fixed excess in the scaled cutoff has paid for rounding. -/
theorem balancedLongCut_exp {F : ℕ → ℝ} {b beta B eps d C w : ℝ} {K m n : ℕ}
    (hw : 0 ≤ w) (heps : 0 ≤ eps) (hd : 0 < d) (hC : 0 ≤ C) (hF : ∀ k, 0 < F k)
    (hKn : K ≤ n) (hK : (B+eps)*w ≤ K)
    (hm : beta*w ≤ m) (hB : b ≤ B) (hB' : 2*b-beta ≤ B)
    (htot : C*Real.exp (d/2-d*eps*w/2)/(1-Real.exp (-d/2)) ≤ 1/4)
    (hinc : ∀ k, K ≤ k → k < n →
      |F (k+1)/F k-1| ≤ C*Real.exp (d*b*w-d*(min k ((m+k)/2):ℕ))) :
    (3/4:ℝ)*F K ≤ F n := by
  let A := C*Real.exp (d/2-d*eps*w/2)
  let r := Real.exp (-d/2)
  have hA : 0 ≤ A := mul_nonneg hC (Real.exp_pos _).le
  have hr : 0 ≤ r := (Real.exp_pos _).le
  have hr' : 0 < 1-r := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  apply balancedHistory_long_cut (e := fun j => A*r^j) hKn hF
      (fun j => mul_nonneg hA (pow_nonneg hr _))
  · intro j hj
    apply (hinc (K+j) (by omega) (by omega)).trans
    dsimp only [A,r]
    rw [mul_assoc C,← Real.exp_nat_mul,← Real.exp_add]
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC
    have hh := mul_le_mul_of_nonneg_left
      (balanced_long_reblocked_floor (j:=j) hw heps hK hm hB hB') hd.le
    linarith only [hh]
  · rw [← mul_sum]
    have hh : ∑ j ∈ range (n-K), r^j ≤ 1/(1-r) := by
      apply (le_div_iff₀ hr').mpr
      rw [geom_sum_mul_neg]
      linarith only [pow_nonneg hr (n-K)]
    exact (mul_le_mul_of_nonneg_left hh hA).trans ((by dsimp [A,r]; ring : A*(1/(1-r)) =
      C*Real.exp (d/2-d*eps*w/2)/(1-Real.exp (-d/2))).trans_le htot)

end Favard
