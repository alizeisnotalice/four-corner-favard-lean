import Favard.BalancedHistoryPartition
import Favard.BalancedHistoryFinalCost

/-! Conditional assembly of the balanced history tail. -/
noncomputable section
open Set MeasureTheory
namespace Favard.BalancedSchedule

def prefixIndex (n : ℕ) (w : ℝ) : ℕ := min n ⌈(1033/1000:ℝ)*w⌉₊

/-- This pointwise analytic input is the output of the lower induction, restated
only for the original prefixes needed by the endpoint. The other input is a
fifth moment at the initial prefix. The schedule supplies the whole threshold cost. -/
def layerRestartInput (a b rho : ℝ) (ls : List Layer) (d : ℕ) (C W : ℝ) : Prop :=
  ∀ (n : ℕ) (w : ℝ), W ≤ w → ∃ (bad : Fin ls.length → Set ℝ),
    (∀ i, (volume.restrict (Ioc a b)).real (bad i) ≤ C*((n:ℝ)+1)^d*Real.exp (-w)) ∧
    ∀ (i : Fin ls.length) (t : ℝ), t ∈ Ioc a b → t ∉ bad i →
      (ls[i].left=0 ∨ threshold rho w ls[i].left < exteriorT (prefixIndex n w) t) →
      exteriorT (prefixIndex n w) t ≤ threshold rho w ls[i].right →
      ∀ k ∈ Finset.Icc (prefixIndex n w) n,
        exteriorQ k n t ≤ Real.exp ((lastLong ls[i]/(1000000000:ℝ))*w)

theorem historyTail_of_restarts {a b rho C W : ℝ} {ls : List Layer} {z : Zone} {d : ℕ}
    (ha : 1/2 < a) (hab : a ≤ b) (hb : b ≤ 1) (hrho : 1 ≤ rho) (hC : 0 ≤ C)
    (hp : checkPartition 0 ls = true) (hc : ∀ i : Fin ls.length, finalCostChecked z ls[i])
    (hlog : Real.log rho ≤ (z.logRho:ℝ)/Q)
    (hfifth : ∀ n : ℕ, (∫ t in Ioc a b, exteriorT n t^5) ≤ C*((n:ℝ)+1)^d*rho^n)
    (hR : layerRestartInput a b rho ls d C W) :
    balancedHistoryTail a b := by
  let V := (volume.restrict (Ioc a b)).real univ
  let K := C*rho+ls.length*C+V*Real.exp W
  have hV : 0 ≤ V := measureReal_nonneg
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  refine ⟨K,hK,d,?_⟩
  intro n w hw
  let P := ((n:ℝ)+1)^d
  have hP : 1 ≤ P := one_le_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) n] : 1 ≤ (n:ℝ)+1)
  by_cases hW : W ≤ w
  · let j := prefixIndex n w
    have hj : j ≤ n := min_le_left _ _
    have hj' : (j:ℝ) ≤ (1033/1000:ℝ)*w+1 :=
      (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.ceil_lt_add_one (mul_nonneg (by norm_num) hw)).le
    obtain ⟨bad,hbad,hrestart⟩ := hR n w hW
    have hf := hfifth j
    have hpoly : ((j:ℝ)+1)^d ≤ P :=
      pow_le_pow_left₀ (by positivity) (add_le_add_left (Nat.cast_le.mpr hj) _) _
    have htail := tail_of_partition (K := C*P) (H := C*P) hj ha hab hb hrho hw (mul_nonneg hC (zero_le_one.trans hP)) hj'
      (hf.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpoly hC) (pow_nonneg (by linarith) _)))
      ls hp bad hbad (fun i t ht hn hlo hhi => ⟨_,(Real.exp_pos _).le,hrestart i t ht hn hlo hhi,by
        dsimp [threshold]
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have h := mul_le_mul_of_nonneg_right (finalCost_sound (hc i) hlog) hw
        change (((ls[i.val].right:ℝ)/1000000+(1033/1000:ℝ)*Real.log rho)*w)/5+
          ((lastLong ls[i.val]:ℝ)/1000000000)*w ≤ balancedHistoryM*w
        calc
          _ = (((lastLong ls[i.val]:ℝ)/1000000000)+
            ((ls[i.val].right:ℝ)/1000000+(1033/1000:ℝ)*Real.log rho)/5)*w := by ring
          _ ≤ _ := h⟩)
    apply htail.trans
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    change C*P*rho+ls.length*(C*P) ≤ K*P
    dsimp only [K]
    nlinarith only [mul_nonneg (mul_nonneg hV (Real.exp_pos W).le) (zero_le_one.trans hP)]
  · apply (measureReal_mono (subset_univ _) : _ ≤ V).trans
    have he := Real.exp_le_exp.mpr (le_of_not_ge hW)
    have hKP : V*Real.exp W ≤ K*P := by
      apply le_trans _ (le_mul_of_one_le_right hK hP)
      dsimp only [K]
      linarith only [mul_nonneg hC (zero_le_one.trans hrho),mul_nonneg (Nat.cast_nonneg (α:=ℝ) ls.length) hC]
    rw [Real.exp_neg,← div_eq_mul_inv]
    exact (le_div_iff₀ (Real.exp_pos _)).mpr ((mul_le_mul_of_nonneg_left he hV).trans hKP)

end Favard.BalancedSchedule
