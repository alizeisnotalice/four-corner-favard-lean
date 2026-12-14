import Favard.BalancedHistoryLayers
/-! Cutoff propagation for the absolute increments of short runs and the relative
increments of long runs, including the rounded half-prefix time. -/
noncomputable section
open Finset
namespace Favard

private theorem balanced_geometric_sum {r : ℝ} (hr : 0 ≤ r) (hr₁ : r < 1) (n : ℕ) :
    ∑ j ∈ range n, r^j ≤ 1/(1-r) := by
  apply (le_div_iff₀ (by linarith)).mpr
  rw [geom_sum_mul_neg]
  linarith [pow_nonneg hr n]

/-- Stability after an absolute-increment cutoff, for every later index in a finite run. -/
theorem balancedHistory_short_cut {F : ℕ → ℝ} {r A : ℝ} {K b : ℕ}
    (hr : 0 ≤ r) (hr₁ : r < 1) (hA : 0 ≤ A) (hK : K ≤ b)
    (hinc : ∀ j < b-K, |F (K+j+1)-F (K+j)| ≤ A*r^j) :
    |F b-F K| ≤ A/(1-r) := by
  have hs (l : ℕ) (hl : l ≤ b-K) :
      |F (K+l)-F K| ≤ A*∑ j ∈ range l, r^j := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [sum_range_succ,mul_add]
      have h := hinc l (by omega)
      have hi := ih (by omega)
      calc
        _ = |(F (K+l)-F K)+(F (K+l+1)-F (K+l))| := by congr 1; ring
        _ ≤ _ := (abs_add_le _ _).trans (add_le_add hi h)
  have hf := hs (b-K) le_rfl
  rw [Nat.add_sub_of_le hK] at hf
  exact hf.trans ((mul_le_mul_of_nonneg_left (balanced_geometric_sum hr hr₁ _) hA).trans_eq (by ring))

/-- Stability for long runs. Relative errors of total mass at most 1/4 can
decrease a positive rate by at most one fourth. -/
theorem balancedHistory_long_cut {F e : ℕ → ℝ} {K b : ℕ} (hK : K ≤ b)
    (hF : ∀ k, 0 < F k) (he : ∀ j, 0 ≤ e j)
    (hinc : ∀ j < b-K, |F (K+j+1)/F (K+j)-1| ≤ e j)
    (hsum : ∑ j ∈ range (b-K), e j ≤ 1/4) :
    (3/4:ℝ)*F K ≤ F b := by
  have hpartial (l : ℕ) (hl : l ≤ b-K) :
      (1-∑ j ∈ range l, e j)*F K ≤ F (K+l) := by
    induction l with
    | zero => simp
    | succ l ih =>
      have hle : l < b-K := by omega
      have hi := ih hle.le
      have hend : e l ≤ 1/4 := (single_le_sum (f:=e) (fun j _ => he j) (mem_range.mpr hle)).trans hsum
      have h := (abs_le.mp (hinc l hle)).1
      have hstep : (1-e l)*F (K+l) ≤ F (K+l+1) := by
        apply (le_div_iff₀ (hF _)).mp
        linarith
      have hsumpos : 0 ≤ ∑ j ∈ range l, e j := sum_nonneg fun j _ => he j
      have hprod := mul_nonneg (mul_nonneg hsumpos (he l)) (hF K).le
      have hbound := mul_le_mul_of_nonneg_left hi (by linarith : 0 ≤ 1-e l)
      rw [sum_range_succ, ← Nat.add_assoc]
      exact (show (1-((∑ j ∈ range l, e j)+e l))*F K ≤
        (1-e l)*((1-∑ j ∈ range l, e j)*F K) by nlinarith only [hprod]).trans (hbound.trans hstep)
  have h := hpartial (b-K) le_rfl
  rw [Nat.add_sub_of_le hK] at h
  exact (mul_le_mul_of_nonneg_right (by linarith : (3/4:ℝ) ≤ 1-∑ j ∈ range (b-K), e j)
    (hF K).le).trans h

/-- The reblocked short run fits in its moved prefix and retains at least half
a digit of decay per additional step, up to the single floor loss. -/
theorem balancedHistory_halftime {m k : ℕ} :
    let l := min k ((m+k)/2)
    l ≤ m+(k-l) ∧ k ≤ 2*l+1 := by
  dsimp
  omega

/-- Beyond both crossing times, the short and long tails lie below the affine line. -/
theorem balancedHistory_crossing {a v d nu beta t : ℝ}
    (hv : 0 ≤ v) (hd : 0 < d) (hnu : nu < d)
    (hshort : (1/2-a)/(v+d) ≤ t)
    (hlong : (1-(d+nu)*beta-2*a)/(2*v+d-nu) ≤ t) :
    1/2-d*t ≤ a+v*t ∧
    (1-(d+nu)*beta-(d-nu)*t)/2 ≤ a+v*t := by
  have h₁ := (div_le_iff₀ (show 0 < v+d by linarith)).mp hshort
  have h₂ := (div_le_iff₀ (show 0 < 2*v+d-nu by linarith)).mp hlong
  constructor <;> nlinarith only [h₁,h₂]

end Favard
