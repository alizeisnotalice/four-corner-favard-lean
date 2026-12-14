import Favard.ExteriorSummabilityIntegral

/-! The final Hölder step for the delayed and balanced history laws, at their original endpoint exponents. -/
noncomputable section
open MeasureTheory Set Finset
namespace Favard

abbrev delayedHistoryP : ℝ := 10009/10000
abbrev delayedCostQ : ℝ := 2001/2000
abbrev tinyAlpha : ℝ := 1/10000

def absoluteRecipCost (k : ℕ) (t : ℝ) : ℝ :=
  energy (k+1) t * |1/energyIncrement (k+1) t - 1/energyIncrement k t|

/-- The normalized Hölder argument needs less than a full `p*` power of the history. -/
private theorem scaled_history_holder {u T X τ q : ℝ} (hq : 1 ≤ q) (hq' : q ≤ delayedCostQ) (hu : 0 ≤ u) (hT : 0 < T) (hX : 0 ≤ X) (hτ : 0 < τ)
    (h₁ : u ≤ T) (h₂ : u ≤ X*T^2) :
    u^q ≤ τ^(tinyAlpha/2) * (1+X^2/τ+T^delayedHistoryP) := by
  let M := 1+X^2/τ+T^delayedHistoryP
  have hTP : 0 ≤ T^delayedHistoryP := Real.rpow_nonneg hT.le _
  have hA : 0 ≤ X^2/τ := div_nonneg (sq_nonneg X) hτ.le
  have hM : 1 ≤ M := by dsimp [M]; linarith
  have hMP : 0 < M := zero_lt_one.trans_le hM
  have htm : T^delayedHistoryP ≤ M := by dsimp [M]; linarith
  have hxm : X^2 ≤ τ*M := by
    have h : X^2/τ ≤ M := by dsimp [M]; linarith
    simpa only [mul_comm τ] using (div_le_iff₀ hτ).mp h
  let e := (q+tinyAlpha)/delayedHistoryP
  have hTe : T^(q+tinyAlpha) ≤ M^e := by
    have h := Real.rpow_le_rpow hTP htm (show 0 ≤ e by dsimp [e,tinyAlpha,delayedHistoryP]; linarith)
    rwa [← Real.rpow_mul hT.le,show delayedHistoryP*e = q+tinyAlpha by dsimp [e,delayedHistoryP,tinyAlpha]; ring] at h
  have hXe : X^tinyAlpha ≤ τ^(tinyAlpha/2)*M^(tinyAlpha/2) := by
    have h := Real.rpow_le_rpow (sq_nonneg X) hxm (show 0 ≤ tinyAlpha/2 by norm_num [tinyAlpha])
    rwa [← Real.rpow_natCast_mul hX,Nat.cast_ofNat,show (2:ℝ)*(tinyAlpha/2)=tinyAlpha by ring, Real.mul_rpow hτ.le hMP.le] at h
  have hred : u^q ≤ X^tinyAlpha * T^(q+tinyAlpha) := by
    calc
      _ = u^(q-tinyAlpha)*u^tinyAlpha := by rw [← Real.rpow_add' hu (by dsimp [tinyAlpha]; linarith : q-tinyAlpha+tinyAlpha ≠ 0)]; congr 1; ring
      _ ≤ T^(q-tinyAlpha)*(X*T^2)^tinyAlpha := mul_le_mul
        (Real.rpow_le_rpow hu h₁ (by dsimp [tinyAlpha]; linarith))
        (Real.rpow_le_rpow hu h₂ (by norm_num [tinyAlpha])) (Real.rpow_nonneg hu _) (Real.rpow_nonneg hT.le _)
      _ = _ := by
        rw [Real.mul_rpow hX (sq_nonneg _), ← Real.rpow_natCast_mul hT.le, mul_left_comm, ← Real.rpow_add hT]
        congr 2; ring
  apply hred.trans
  calc
    _ ≤ (τ^(tinyAlpha/2)*M^(tinyAlpha/2))*M^e := mul_le_mul hXe hTe (Real.rpow_nonneg hT.le _) (by positivity)
    _ = τ^(tinyAlpha/2)*M^(tinyAlpha/2+e) := by rw [mul_assoc,Real.rpow_add hMP]
    _ ≤ τ^(tinyAlpha/2)*M := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (Real.rpow_le_rpow_of_exponent_le hM (by dsimp [e,tinyAlpha,delayedHistoryP]; norm_num [delayedCostQ] at hq'; linarith : tinyAlpha/2+e ≤ 1)).trans_eq (Real.rpow_one _)

def delayedHistoryMax (k : ℕ) (t : ℝ) : ℝ := max (exteriorT k t) (exteriorT (k+1) t)

/-- Absolute reciprocal changes of the true rates, including both signs of the increment. -/
theorem absoluteRecipCost_holder {q : ℝ} (hq : 1 ≤ q) (hq' : q ≤ delayedCostQ) {k m : ℕ} (hm : m ≤ k) {t τ : ℝ} (ht : 1/2 < t) (hu : t ≤ 1) (hτ : 0 < τ) :
    (absoluteRecipCost k t)^q ≤ (2*((k+1:ℕ):ℝ)+1)^q * τ^(tinyAlpha/2) *
      (1+(reciprocalBlockX k m t)^2/τ + (delayedHistoryMax k t)^delayedHistoryP) := by
  let n := k+1
  let P := 2*(n:ℝ)+1
  let T := delayedHistoryMax k t
  have hP : 0 < P := by dsimp [P]; positivity
  have hd (i : ℕ) := energyIncrement_pos i ht hu
  have hTₙ (i : ℕ) : 0 < exteriorT i t := div_pos (zero_lt_one.trans_le (exteriorHistory_one_le _ _)) (hd _)
  have hT : 0 < T := (hTₙ k).trans_le (le_max_left _ _)
  have hN (j : ℕ) (hjk : k ≤ j) : energy n t ≤ P*exteriorHistory j t := by
    have hsum := Finset.sum_le_sum (s:=range n) (fun i hi => exteriorHistory_dominates (j:=i) (n:=j) (by dsimp [n] at hi; have := mem_range.mp hi; omega) t)
    simp only [sum_const, card_range, nsmul_eq_mul] at hsum
    rw [energy_eq_sum]; dsimp [P]; nlinarith only [hsum,exteriorHistory_one_le j t]
  have hE := zero_le_one.trans (energy_ge_one n t)
  have hpos : 0 ≤ absoluteRecipCost k t := mul_nonneg hE (abs_nonneg _)
  have hkRat : energy n t / energyIncrement k t ≤ P*T := by
    have h := div_le_div_of_nonneg_right (hN k le_rfl) (hd k).le
    rw [mul_div_assoc] at h; exact h.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hP.le)
  have hnRat : energy n t / energyIncrement n t ≤ P*T := by
    have h := div_le_div_of_nonneg_right (hN n (Nat.le_succ k)) (hd n).le
    rw [mul_div_assoc] at h; exact h.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hP.le)
  have hcost : absoluteRecipCost k t ≤ P*T := by
    unfold absoluteRecipCost; change energy n t * |_| ≤ P*T
    rw [← abs_of_nonneg hE,← abs_mul,mul_sub,mul_one_div,mul_one_div,abs_le]
    exact ⟨by linarith [div_nonneg hE (hd n).le], by linarith [div_nonneg hE (hd k).le]⟩
  have hrat : energyIncrement m t / energyIncrement k t ≤ T :=
    (div_le_div_of_nonneg_right (exteriorHistory_dominates hm t) (hd k).le).trans (le_max_left _ _)
  have heq : absoluteRecipCost k t = (energy n t/energyIncrement n t) * |reciprocalBlockX k m t| *
      (energyIncrement m t/energyIncrement k t) := by
    unfold absoluteRecipCost reciprocalBlockX
    change energy n t*|1/energyIncrement n t-1/energyIncrement k t| = _
    have he : 1/energyIncrement n t-1/energyIncrement k t = (energyIncrement k t-energyIncrement n t)/(energyIncrement n t*energyIncrement k t) := by field_simp [(hd n).ne',(hd k).ne']
    rw [he,abs_div,abs_of_pos (mul_pos (hd _) (hd _)),abs_sub_comm,abs_div,abs_of_pos (hd _)]
    change _ = energy n t / energyIncrement n t * (|energyIncrement n t-energyIncrement k t|/energyIncrement m t) * _
    field_simp [(hd n).ne',(hd k).ne',(hd m).ne']
  have hl : absoluteRecipCost k t/P ≤ |reciprocalBlockX k m t| *T^2 := by
    apply (div_le_iff₀ hP).mpr; rw [heq]
    calc
      _ ≤ (P*T)*|reciprocalBlockX k m t| *T := mul_le_mul (mul_le_mul_of_nonneg_right hnRat (abs_nonneg _)) hrat
        (div_nonneg (hd m).le (hd k).le) (by positivity)
      _ = _ := by ring
  have h := scaled_history_holder hq hq' (div_nonneg hpos hP.le) hT (abs_nonneg _) hτ
    ((div_le_iff₀ hP).mpr (hcost.trans_eq (mul_comm _ _))) hl
  rw [Real.div_rpow hpos hP.le,sq_abs] at h
  have he := (div_le_iff₀ (Real.rpow_pos_of_pos hP _)).mp h
  exact he.trans_eq (by change _ = P^q*_*_; ring)

end Favard
