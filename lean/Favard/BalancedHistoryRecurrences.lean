import Favard.BalancedHistoryHolder
import Favard.BalancedHistoryCutoff

/-! Applying an opposing law before the cutoff costs the exact stage exponent. -/
noncomputable section
namespace Favard.BalancedSchedule

def recurrenceCost (alpha previous cap c cut : ℝ) : ℝ :=
  (1+alpha)*previous+alpha*cap+c*cut

/-- The one-step lower estimate up to a linear cutoff with one ceiling digit.
The factor for that digit is displayed explicitly. -/
theorem historyR_lower_before_cut {i h k : ℤ} {alpha previous cap cut C w : ℝ}
    (ha : 0 < alpha) (hk : (i:ℝ)+alpha*h=(1+alpha)*k) {P : List ℤ} {n : ℕ} {t : ℝ}
    (ht : 1/2 < t) (hu : t ≤ 1) (hC : 0 < C)
    (hcut : (n:ℝ) ≤ cut*w+1)
    (hprev : Real.exp (-previous*w) ≤ historyR P k n t)
    (hopp : historyR P h n t ≤ C*Real.exp (cap*w))
    (hc : 0 ≤ tiltPsi i+alpha*tiltPsi h-(1+alpha)*tiltPsi k) :
    let c := tiltPsi i+alpha*tiltPsi h-(1+alpha)*tiltPsi k
    (Real.exp (-c)/(C^alpha))*Real.exp (-recurrenceCost alpha previous cap c cut*w) ≤ historyR P i n t := by
  let c := tiltPsi i+alpha*tiltPsi h-(1+alpha)*tiltPsi k
  have hprev' : Real.exp ((-previous*w)*(1+alpha)) ≤ (historyR P k n t)^(1+alpha) := by
    rw [Real.exp_mul]
    exact Real.rpow_le_rpow (Real.exp_pos _).le hprev (by linarith)
  have hO : 0 < historyR P h n t := historyR_pos P h n ht hu
  have hopp' : (historyR P h n t)^alpha ≤ C^alpha*Real.exp ((cap*w)*alpha) := by
    rw [Real.exp_mul,← Real.mul_rpow hC.le (Real.exp_pos _).le]
    exact Real.rpow_le_rpow hO.le hopp ha.le
  have hd : Real.exp (-c*(cut*w+1)) ≤ Real.exp (-c*n) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hcut (neg_nonpos.mpr hc))
  change (Real.exp (-c)/(C^alpha))*Real.exp (-recurrenceCost alpha previous cap c cut*w) ≤ _
  calc
    _ = (C^alpha)⁻¹*Real.exp (-c+(-recurrenceCost alpha previous cap c cut*w)) := by
      rw [Real.exp_add]
      ring
    _ = (C^alpha)⁻¹*Real.exp
        ((-c*(cut*w+1)+(-previous*w)*(1+alpha))+-((cap*w)*alpha)) := by
      congr 2
      unfold recurrenceCost
      ring
    _ = (Real.exp (-c*(cut*w+1))*Real.exp ((-previous*w)*(1+alpha))) /
        (C^alpha*Real.exp ((cap*w)*alpha)) := by
      rw [Real.exp_add,Real.exp_add,Real.exp_neg]
      ring
    _ ≤ (Real.exp (-c*n)*(historyR P k n t)^(1+alpha))/(historyR P h n t)^alpha :=
      div_le_div₀ (mul_nonneg (Real.exp_pos _).le
        (Real.rpow_nonneg (historyR_pos P k n ht hu).le _))
        (mul_le_mul hd hprev' (Real.exp_pos _).le (Real.exp_pos _).le)
        (Real.rpow_pos_of_pos hO _) hopp'
    _ ≤ _ := historyR_lower_compare ha hk P n ht hu

/-- Reblocking the increment divides by the rate of a short remaining run.
A lower bound for that denominator costs exactly its short exponent. -/
theorem historyR_reblocked_increment (P : List ℤ) (h : ℤ) (k l : ℕ) {t S w d C : ℝ}
    (ht : 1/2 < t) (hu : t ≤ 1) (hC : 0 ≤ C)
    (hshort : Real.exp (-S*w) ≤ historyR (P++List.replicate k h) h l t)
    (hinc : |historyR (P++List.replicate k h) h (l+1) t-
      historyR (P++List.replicate k h) h l t| ≤ C*Real.exp (w/2-d*l)) :
    |historyR P h (k+l+1) t/historyR P h (k+l) t-1| ≤
      C*Real.exp ((1/2+S)*w-d*l) := by
  rw [historyR_reblock P h k l ht hu]
  let r := historyR (P++List.replicate k h) h l t
  have hr : 0 < r := historyR_pos _ _ _ ht hu
  conv_lhs => rw [← div_self hr.ne',← sub_div,abs_div,abs_of_pos hr]
  calc
    _ ≤ (C*Real.exp (w/2-d*l))/Real.exp (-S*w) :=
      div_le_div₀ (by positivity) hinc (Real.exp_pos _) hshort
    _ = _ := by
      rw [mul_div_assoc C,← Real.exp_sub]
      congr 2
      ring

end Favard.BalancedSchedule
