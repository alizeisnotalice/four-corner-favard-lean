import Favard.RefinedMomentScales

/-! Angular test formulation of the local square, short inverse and long inverse estimates. -/
noncomputable section
open Set MeasureTheory Finset
namespace Favard

def refinedTest (μ : Measure ℝ) (f : ℝ → ℝ) (budget : ℝ) : Prop := Integrable f μ ∧ (∫ t, f t ∂μ) ≤ budget

def refinedHistoryPrefix (μ : Measure ℝ) (d : ℕ → ℝ → ℝ) (k : ℕ) : ℝ :=
  1+∑ u ∈ range k, ∫ t, smoothCost d u t ∂μ

/-- Form of (6) after multiplying the square and short inverse bin means by the common
weight and summing bins. The long inverse term uses (7), with r=9/8. -/
def refinedEarlyTest (μ : Measure ℝ) (d : ℕ → ℝ → ℝ) (i k m : ℕ) (pol C : ℝ) : Prop :=
  ∃ R : ℝ → ℝ, (∀ᵐ t ∂μ, 0 < R t) ∧
    let Q := smoothQ d i m
    let w := fun t => refinedWeight (Q t) (d m t) (R t)
    Integrable w μ ∧
    refinedTest μ (fun t => w t*(smoothX d k m t^2/(d m t^(1/3:ℝ)*R t^(2/3:ℝ))+
      smoothQ d m (k+1) t^refinedP/refinedRho^m)) (C*∫ t, w t ∂μ) ∧
    refinedTest μ (fun t => R t/refinedTau^m + (Q t^refinedP*d i t^refinedR)/refinedInverseQuota pol m i) C

/-- The late numerator uses only the ordinary relative square test and short inverse tests. -/
def refinedLateTestAt (μ : Measure ℝ) (d : ℕ → ℝ → ℝ) (i k m : ℕ) (σ C : ℝ) : Prop :=
  refinedTest μ (fun t => smoothX d k m t^2/σ^m + smoothQ d i (k+1) t^refinedP/refinedRho^m +
    smoothQ d m (k+1) t^refinedP/refinedRho^m) C

def refinedLateTest (μ : Measure ℝ) (d : ℕ → ℝ → ℝ) (i k m : ℕ) (C : ℝ) : Prop :=
  refinedLateTestAt μ d i k m (9/16) C

theorem refined_Q_history {d : ℕ → ℝ → ℝ} {t : ℝ} (hd : ∀ j, 0 < d j t) {i m : ℕ} (hi : i ≤ m) :
    smoothQ d i m t ≤ 1+∑ u ∈ range m, smoothCost d u t := by
  induction m generalizing i with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero hi; simp [smoothQ,(hd 0).ne']
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le hi with rfl | h
    · simp only [smoothQ,div_self (hd _).ne',le_add_iff_nonneg_right]
      exact sum_nonneg (fun j _ => smoothCost_nonneg (fun l => (hd l).le) j)
    · have hpos := (hd i).le
      have hsum : d i t ≤ ∑ j ∈ range (m+1), d j t := single_le_sum (fun j _ => (hd j).le) (mem_range.mpr h)
      have he : d i t ≤ smoothEnergy d (m+1) t := by unfold smoothEnergy; linarith
      have hdiff : smoothQ d i (m+1) t - smoothQ d i m t ≤ smoothCost d m t := by
        calc
          _ = d i t * (1/d (m+1) t-1/d m t) := by unfold smoothQ; ring
          _ ≤ d i t * max (1/d (m+1) t-1/d m t) 0 := mul_le_mul_of_nonneg_left (le_max_left _ _) hpos
          _ ≤ _ := mul_le_mul_of_nonneg_right he (le_max_right _ _)
      rw [sum_range_succ]; linarith only [hdiff,ih (Nat.le_of_lt_succ h)]

theorem refined_Q_integral {μ : Measure ℝ} [IsFiniteMeasure μ] {d : ℕ → ℝ → ℝ} (hd : ∀ᵐ t ∂μ, ∀ j, 0 < d j t)
    (hc : ∀ j, Integrable (smoothCost d j) μ) {i m k : ℕ} (hi : i ≤ m) (hm : m ≤ k)
    (hQ : Integrable (smoothQ d i m) μ) :
    (∫ t, smoothQ d i m t ∂μ) ≤ (1+μ.real univ)*refinedHistoryPrefix μ d k := by
  have hB (j : ℕ) : 0 ≤ ∫ t, smoothCost d j t ∂μ := integral_nonneg_of_ae (hd.mono fun _ ht => smoothCost_nonneg (fun l => (ht l).le) j)
  have hle : ∀ᵐ t ∂μ, smoothQ d i m t ≤ 1+∑ u ∈ range k, smoothCost d u t := by
    filter_upwards [hd] with t ht
    apply (refined_Q_history ht hi).trans
    exact add_le_add_right (sum_le_sum_of_subset_of_nonneg (range_mono hm) (fun j _ _ => smoothCost_nonneg (fun l => (ht l).le) j)) _
  have h := integral_mono_ae hQ ((integrable_const _).add (integrable_finsetSum (range k) (fun u _ => hc u))) hle
  change _ ≤ ∫ t, 1+∑ u ∈ range k, smoothCost d u t ∂μ at h
  rw [integral_add (integrable_const _) (integrable_finsetSum _ (fun u _ => hc u)),integral_const,integral_finsetSum _ (fun u _ => hc u),smul_eq_mul,mul_one] at h
  dsimp [refinedHistoryPrefix]; nlinarith only [h,mul_nonneg (measureReal_nonneg (μ:=μ) (s:=univ)) (sum_nonneg fun u (_ : u ∈ range k) => hB u)]

end Favard
