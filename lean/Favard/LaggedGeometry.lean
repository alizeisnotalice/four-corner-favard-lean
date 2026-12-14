import Favard.LaggedLaw
import Favard.InteriorPositive
import Favard.ExteriorSummabilityHistory

/-! The spatial triangle and the history change of coordinates on the first gap. -/

noncomputable section
open Set
namespace Favard

theorem laggedDigit_abs_le (d : DifferenceDigit) : |laggedDigit d| ≤ 1 := by
  rcases d with ⟨a,b⟩
  fin_cases a <;> fin_cases b <;> norm_num [laggedDigit, differenceDigit]

theorem laggedDigit_cases (d : DifferenceDigit) :
    laggedDigit d = -1 ∨ laggedDigit d = 0 ∨ laggedDigit d = 1 := by
  rcases d with ⟨a,b⟩
  fin_cases a <;> fin_cases b <;> norm_num [laggedDigit, differenceDigit]

theorem laggedTerminal_even (U y : ℝ) : laggedTerminal U (-y) = laggedTerminal U y := by
  unfold laggedTerminal laggedClose
  simp only [laggedDigitAverage_eq]
  have he (x : ℝ) : tent (-x) = tent x := by simp [tent]
  rw [show (4*(-y)+(3-U)*(-1))/(1+U) = -((4*y+(3-U)*1)/(1+U)) by ring,
    show (4*(-y)+(3-U)*0)/(1+U) = -((4*y+(3-U)*0)/(1+U)) by ring,
    show (4*(-y)+(3-U)*1)/(1+U) = -((4*y+(3-U)*(-1))/(1+U)) by ring, he, he, he]
  ring

private theorem laggedTerminal_upper {U : ℝ} (ha : 7/10 ≤ U) (hb : U ≤ 4/5) (y : ℝ) :
    laggedTerminal U y ≤ 4*tent y := by
  have hA : 0 < 1+U := by linarith
  have hsv : 0 ≤ 3-U := by linarith
  have hD (d : DifferenceDigit) : |(3-U)*laggedDigit d| ≤ 3-U := by
    rw [abs_mul, abs_of_nonneg hsv]
    simpa only [mul_one] using (mul_le_mul_of_nonneg_left (laggedDigit_abs_le d) hsv)
  have hterm (d : DifferenceDigit) : tent ((4*y+(3-U)*laggedDigit d)/(1+U)) ≤ 4*tent y := by
    have htri : 4*|y| ≤ |4*y+(3-U)*laggedDigit d| + (3-U) := by
      have h := abs_sub (4*y+(3-U)*laggedDigit d) ((3-U)*laggedDigit d)
      rw [add_sub_cancel_right, abs_mul, abs_of_nonneg (show 0 ≤ (4:ℝ) by norm_num)] at h
      linarith only [h,hD d]
    unfold tent
    rw [abs_div, abs_of_pos hA]
    apply max_le
    · have hmax : 1-|y| ≤ max (1-|y|) 0 := le_max_left _ _
      have hp : 0 ≤ (4*max (1-|y|) 0)*U :=
        mul_nonneg (by positivity) (by linarith)
      have hratio : ((1+U)-|4*y+(3-U)*laggedDigit d|)/(1+U) ≤ 4*max (1-|y|) 0 :=
        (div_le_iff₀ hA).mpr (by linarith only [htri,hmax,hp])
      rwa [sub_div, div_self hA.ne'] at hratio
    · positivity
  -- The summands share the same uniform upper bound.
  unfold laggedTerminal laggedClose laggedDigitAverage
  rw [show 4*tent y = (1/4) * ∑ _ : DifferenceDigit, 4*tent y from
    (laggedDigitAverage_const (4*tent y)).symm]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun d _ => hterm d) (by norm_num)

private theorem laggedTerminal_lower_nonneg {U : ℝ} (ha : 7/10 ≤ U) (hb : U ≤ 4/5)
    {y : ℝ} (hy : 0 ≤ y) : (1/32)*tent y ≤ laggedTerminal U y := by
  have hA : 0 < 1+U := by linarith
  let r := 4*y
  let A := 1+U
  let V := 3-U
  have he : laggedTerminal U y =
      (tent ((r-V)/A) + 2*tent (r/A) + tent ((r+V)/A))/4 := by
    unfold laggedTerminal laggedClose
    rw [laggedDigitAverage_eq]
    simp [r,A,V,sub_eq_add_neg]
  rw [he]
  have h01 := tent_nonneg ((r-V)/A)
  have h02 := tent_nonneg (r/A)
  have h03 := tent_nonneg ((r+V)/A)
  have ht := tent_nonneg y
  have htle : tent y ≤ 1 := max_le (sub_le_self _ (abs_nonneg _)) zero_le_one
  by_cases h1 : r ≤ 1
  · have hz : 0 ≤ r/A := div_nonneg (by dsimp [r]; positivity) hA.le
    have hx : r/A ≤ 3/5 := (div_le_iff₀ hA).mpr (by
      change r ≤ (3/5)*(1+U)
      linarith only [h1,ha])
    have hl : 1-r/A ≤ tent (r/A) := by unfold tent; rw [abs_of_nonneg hz]; exact le_max_left _ _
    linarith
  by_cases h2 : r ≤ V
  · have hz : (r-V)/A ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hA.le
    have hx : -(4/5:ℝ) ≤ (r-V)/A := (le_div_iff₀ hA).mpr (by dsimp [A,V] at *; linarith)
    have hl : 1+(r-V)/A ≤ tent ((r-V)/A) := by
      unfold tent; rw [abs_of_nonpos hz, sub_neg_eq_add]; exact le_max_left _ _
    linarith
  have hz : 0 ≤ (r-V)/A := div_nonneg (by linarith) hA.le
  by_cases h3 : y ≤ 1
  · have hy' : tent y = 1-y := by
      unfold tent
      rw [abs_of_nonneg hy, max_eq_left (by linarith)]
    have ha' : 0 ≤ 4-2*A := by dsimp [A]; linarith
    have hq : 2*(1-y) ≤ (4*(1-y))/A := (le_div_iff₀ hA).mpr
      (by nlinarith only [mul_nonneg (show 0 ≤ 1-y by linarith) ha'])
    have eq : (4*(1-y))/A = 1-(r-V)/A := by
      rw [eq_sub_iff_add_eq, ← add_div]
      rw [show 4*(1-y)+(r-V) = A by dsimp [A,V,r]; ring, div_self hA.ne']
    have hl := hq.trans_eq eq
    have hll : 1-(r-V)/A ≤ tent ((r-V)/A) := by
      unfold tent
      rw [abs_of_nonneg hz]
      exact le_max_left _ _
    rw [hy']
    linarith
  · have hy' : tent y = 0 := by unfold tent; rw [abs_of_nonneg hy]; exact max_eq_right (by linarith)
    rw [hy']
    linarith

/-- Direct two-sided comparison with an unshifted triangle. -/
theorem laggedTerminal_compare {U : ℝ} (ha : 7/10 ≤ U) (hb : U ≤ 4/5) (y : ℝ) :
    (1/32)*tent y ≤ laggedTerminal U y ∧ laggedTerminal U y ≤ 4*tent y := by
  refine ⟨?_, laggedTerminal_upper ha hb y⟩
  rcases le_total 0 y with hy | hy
  · exact laggedTerminal_lower_nonneg ha hb hy
  · simpa only [laggedTerminal_even, tent, abs_neg] using
      (laggedTerminal_lower_nonneg ha hb (show 0 ≤ -y by linarith))

/-- The exact transformed interval for the closed first gap. -/
theorem laggedU_mem_first_gap {t : ℝ} (ht : t ∈ Icc (14809/19751:ℝ) (118511/157969)) :
    laggedU t ∈ Icc (157969/210671:ℝ) (19751/26329) := by
  have hden : 0 < 1+4*t := by linarith [ht.1]
  unfold laggedU
  constructor
  · exact (le_div_iff₀ hden).mpr (by linarith [ht.2])
  · exact (div_le_iff₀ hden).mpr (by linarith [ht.1])

theorem laggedU_mem_walls {t : ℝ} (ht : t ∈ Icc (14809/19751:ℝ) (118511/157969)) :
    laggedU t ∈ Icc (13821/18432:ℝ) (13827/18432) := by
  obtain ⟨hl,hu⟩ := laggedU_mem_first_gap ht
  exact ⟨by linarith only [hl], by linarith only [hu]⟩

/-- The two energy increments differ by a uniformly controlled endpoint factor. -/
theorem energyIncrement_compare_laggedRate (n : ℕ) {t : ℝ}
    (ht : t ∈ Icc (14809/19751:ℝ) (118511/157969)) :
    (1/8)*laggedRate n (laggedU t) ≤ energyIncrement (n+1) t ∧
      energyIncrement (n+1) t ≤ 16*laggedRate n (laggedU t) := by
  obtain ⟨hl,hu⟩ := laggedU_mem_first_gap ht
  have hL : 7/10 ≤ laggedU t := by linarith only [hl]
  have hU : laggedU t ≤ 4/5 := by linarith only [hu]
  have htL : 1/2 ≤ t := by linarith only [ht.1]
  have htU : t ≤ 1 := by linarith only [ht.2]
  rw [energyIncrement_eq_laggedAverage n htL htU]
  obtain ⟨hlo,hup⟩ := show
      (∀ y, (1/32)*tent y ≤ laggedTerminal (laggedU t) y) ∧
      (∀ y, laggedTerminal (laggedU t) y ≤ 4*tent y) from
    ⟨fun y => (laggedTerminal_compare hL hU y).1, fun y => (laggedTerminal_compare hL hU y).2⟩
  have h1 := laggedAverage_mono n (laggedU t) hlo
  have h2 := laggedAverage_mono n (laggedU t) hup
  rw [laggedAverage_const_mul] at h1 h2
  unfold laggedRate
  constructor
  · nlinarith only [mul_le_mul_of_nonneg_left h1 (show 0 ≤ (4:ℝ)^n by positivity)]
  · nlinarith only [mul_le_mul_of_nonneg_left h2 (show 0 ≤ (4:ℝ)^n by positivity)]

theorem laggedRate_pos_first_gap (n : ℕ) {t : ℝ}
    (ht : t ∈ Icc (14809/19751:ℝ) (118511/157969)) :
    0 < laggedRate n (laggedU t) := by
  have he := energyIncrement_pos (n+1) (t := t) (by linarith only [ht.1]) (by linarith only [ht.2])
  linarith only [he,(energyIncrement_compare_laggedRate n ht).2]

/-- The running maximum of the genuine delayed increments with initial floor one. -/
def laggedHistory : ℕ → ℝ → ℝ
  | 0, U => max 1 (laggedRate 0 U)
  | n+1, U => max (laggedHistory n U) (laggedRate (n+1) U)

def laggedT (n : ℕ) (U : ℝ) : ℝ := laggedHistory n U / laggedRate n U

private theorem laggedHistory_one_le (n : ℕ) (U : ℝ) : 1 ≤ laggedHistory n U := by
  induction n with
  | zero => exact le_max_left _ _
  | succ n ih => exact ih.trans (le_max_left _ _)

private theorem compare_histories (n : ℕ) {t : ℝ}
    (ht : t ∈ Icc (14809/19751:ℝ) (118511/157969)) :
    exteriorHistory (n+1) t ≤ 16*laggedHistory n (laggedU t) ∧
      laggedHistory n (laggedU t) ≤ 8*exteriorHistory (n+1) t := by
  have htL : 1/2 ≤ t := by linarith only [ht.1]
  have htU : t ≤ 1 := by linarith only [ht.2]
  have h0 : energyIncrement 0 t ≤ 1 := by
    rw [energyIncrement_zero htL htU, div_le_iff₀ (by linarith : 0 < 1+t)]
    linarith
  induction n with
  | zero =>
    simp only [exteriorHistory, laggedHistory, max_eq_left h0]
    obtain ⟨ha,hb⟩ := energyIncrement_compare_laggedRate 0 ht
    constructor <;> apply max_le
    · linarith only [le_max_left (1:ℝ) (laggedRate 0 (laggedU t))]
    · exact hb.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))
    · linarith only [le_max_left (1:ℝ) (energyIncrement 1 t)]
    · linarith only [ha, le_max_right (1:ℝ) (energyIncrement 1 t)]
  | succ n ih =>
    simp only [exteriorHistory, laggedHistory]
    change max (exteriorHistory (n+1) t) (energyIncrement (n+1+1) t) ≤
        16*max (laggedHistory n (laggedU t)) (laggedRate (n+1) (laggedU t)) ∧
      max (laggedHistory n (laggedU t)) (laggedRate (n+1) (laggedU t)) ≤
        8*max (exteriorHistory (n+1) t) (energyIncrement (n+1+1) t)
    obtain ⟨ha,hb⟩ := energyIncrement_compare_laggedRate (n+1) ht
    constructor <;> apply max_le
    · exact ih.1.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))
    · exact hb.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))
    · exact ih.2.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))
    · linarith only [ha, le_max_right (exteriorHistory (n+1) t) (energyIncrement (n+1+1) t)]

/-- The normalized history ratio in (3) is comparable at every depth on \(J_1\). -/
theorem exteriorT_compare_laggedT (n : ℕ) {t : ℝ}
    (ht : t ∈ Icc (14809/19751:ℝ) (118511/157969)) :
    exteriorT (n+1) t ≤ 128*laggedT n (laggedU t) ∧
      laggedT n (laggedU t) ≤ 128*exteriorT (n+1) t := by
  have h1 : 1/2 < t := by linarith only [ht.1]
  have h2 : t ≤ 1 := by linarith only [ht.2]
  have hD := energyIncrement_pos (n+1) h1 h2
  obtain ⟨hr,hr'⟩ := energyIncrement_compare_laggedRate n ht
  have hL := laggedRate_pos_first_gap n ht
  have hm := compare_histories n ht
  have hH := laggedHistory_one_le n (laggedU t)
  have hE := exteriorHistory_one_le (n+1) t
  unfold exteriorT laggedT
  constructor
  · rw [← mul_div_assoc, div_le_div_iff₀ hD hL]
    linarith only [
      mul_le_mul_of_nonneg_right hm.1 hL.le,
      mul_le_mul_of_nonneg_left hr (by linarith : 0 ≤ 128*laggedHistory n (laggedU t))]
  · rw [← mul_div_assoc, div_le_div_iff₀ hL hD]
    linarith only [
      mul_le_mul_of_nonneg_right hm.2 hD.le,
      mul_le_mul_of_nonneg_left hr' (by linarith : 0 ≤ 8*exteriorHistory (n+1) t)]

end Favard
