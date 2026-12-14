import Favard.DelayedMoment

/-! Absolute reciprocal variation from a polynomial history moment and relative square decay. -/
noncomputable section
open MeasureTheory Set Finset Filter
namespace Favard

/-- The polynomial history moment delivered by the delayed and balanced schedule arguments. -/
def delayedHistoryMomentInput (a b : ℝ) : Prop := ∃ K : ℝ, 0 ≤ K ∧ ∃ d : ℕ, ∀ k : ℕ,
  (∫ t in Ioc a b, exteriorT k t ^ delayedHistoryP) ≤ K*((k:ℝ)+1)^d

def delayedMomentDecay : ℝ := exteriorTau^(tinyAlpha/2)

theorem delayedMomentDecay_mem : 0 < delayedMomentDecay ∧ delayedMomentDecay < 1 :=
  ⟨by unfold delayedMomentDecay; positivity, Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num [tinyAlpha])⟩

private theorem absoluteCost_nonneg (k : ℕ) (t : ℝ) : 0 ≤ absoluteRecipCost k t :=
  mul_nonneg (zero_le_one.trans (energy_ge_one _ _)) (abs_nonneg _)

private theorem continuousOn_absoluteCost {a b : ℝ} (ha : 1/2 < a) (hb : b ≤ 1) (k : ℕ) : ContinuousOn (absoluteRecipCost k) (Icc a b) := by
  have hi (j : ℕ) := (continuousOn_energyIncrement j).mono (Icc_subset_Icc ha.le hb)
  have hinv (j : ℕ) : ContinuousOn (fun t => 1/energyIncrement j t) (Icc a b) :=
    continuousOn_const.div (hi _) (fun _ ht => (energyIncrement_pos j (ha.trans_le ht.1) (ht.2.trans hb)).ne')
  exact ((continuousOn_energy _).mono (Icc_subset_Icc ha.le hb)).mul ((hinv _).sub (hinv _)).abs

/-- Exponential decay, up to a polynomial, holds for the complete absolute cost at every
moment in `[1,2001/2000]`. -/
theorem delayed_absolute_cost_decay {a b H q : ℝ} (ha : 1/2 < a) (hab : a ≤ b) (hb : b ≤ 1)
    (hH : 0 ≤ H) (hX : exteriorDifferenceMomentInput a b H) (hT : delayedHistoryMomentInput a b)
    (hq : 1 ≤ q) (hq' : q ≤ delayedCostQ) :
    ∃ A : ℝ, 0 < A ∧ ∃ D : ℕ, ∀ k : ℕ, 1 ≤ k →
      (∫ t in Ioc a b, absoluteRecipCost k t^q) ≤ A*((k:ℝ)+1)^D*delayedMomentDecay^(k/2) := by
  obtain ⟨K,hK,d,hHist⟩ := hT
  let μ := volume.restrict (Ioc a b)
  have : IsFiniteMeasure μ := by dsimp [μ]; infer_instance
  let V := volume.real (Ioc a b)
  have hV : 0 ≤ V := measureReal_nonneg
  let J := 1+V+H/exteriorTau+2*K*(2:ℝ)^d
  have hJ : 0 < J := by dsimp [J]; positivity
  refine ⟨9*J,by positivity,d+2,?_⟩
  intro k hk
  let n := k+1
  let m := (n+1)/2
  let l := n/2
  have hl : 1 ≤ l := by dsimp [l,n]; omega
  have hmk : m ≤ k := by dsimp [m,n]; omega
  have hlm : l ≤ m := by dsimp [l,m]; omega
  have hn : k+1=m+l := by dsimp [m,l,n]; omega
  let U := exteriorTau^l
  have hU : 0 < U := by dsimp [U]; positivity
  have hXbound : (∫ t, reciprocalBlockX k m t^2 ∂μ)/U ≤ H/exteriorTau := by
    have h := hX m (l-1) (by omega)
    rw [show m+(l-1)+1=k+1 by omega,show m+(l-1)=k by omega] at h
    apply (div_le_iff₀ hU).mpr; apply h.trans_eq
    dsimp [U]; conv_rhs => rw [show l=(l-1)+1 by omega,pow_succ]; field_simp
  have hcont (j : ℕ) := exteriorT_continuousOn ha hb j
  have htI (j : ℕ) : Integrable (fun t => exteriorT j t^delayedHistoryP) μ :=
    (((hcont j).rpow_const (fun _ _ => Or.inr (by norm_num [delayedHistoryP]))).intervalIntegrable_of_Icc hab).1
  have htmax : Integrable (fun t => delayedHistoryMax k t^delayedHistoryP) μ :=
    ((((hcont k).sup (hcont n)).rpow_const (fun _ _ => Or.inr (by norm_num [delayedHistoryP]))).intervalIntegrable_of_Icc hab).1
  have hxI : Integrable (fun t => reciprocalBlockX k m t^2) μ := by
    have hD (j : ℕ) := (continuousOn_energyIncrement j).mono (Icc_subset_Icc ha.le hb)
    have hD' : ContinuousOn (reciprocalBlockX k m) (Icc a b) := ((hD _).sub (hD _)).div (hD _)
      (fun _ ht => (energyIncrement_pos m (ha.trans_le ht.1) (ht.2.trans hb)).ne')
    exact ((hD'.pow 2).intervalIntegrable_of_Icc hab).1
  let N := (k:ℝ)+1
  have hN : 1 ≤ N := by dsimp [N]; linarith [Nat.cast_nonneg (α:=ℝ) k]
  have hd : 1 ≤ N^d := one_le_pow₀ hN
  have hmt : (∫ t, delayedHistoryMax k t^delayedHistoryP ∂μ) ≤ 2*K*2^d*N^d := by
    have he : ∀ᵐ t ∂μ, delayedHistoryMax k t^delayedHistoryP ≤ exteriorT k t^delayedHistoryP+exteriorT n t^delayedHistoryP := by
      filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioc a b) measurableSet_Ioc] with t ht
      have hp (j : ℕ) : 0 ≤ exteriorT j t := div_nonneg (zero_le_one.trans (exteriorHistory_one_le _ _)) (energyIncrement_nonneg _ _)
      unfold delayedHistoryMax; rcases le_total (exteriorT k t) (exteriorT n t) with h | h
      · rw [max_eq_right h]; exact le_add_of_nonneg_left (Real.rpow_nonneg (hp _) _)
      · rw [max_eq_left h]; exact le_add_of_nonneg_right (Real.rpow_nonneg (hp _) _)
    have hm := integral_mono_ae htmax ((htI k).add (htI n)) he
    change _ ≤ ∫ t, exteriorT k t^delayedHistoryP+exteriorT n t^delayedHistoryP ∂μ at hm
    rw [integral_add (htI k) (htI n)] at hm
    have hnN : (n:ℝ)+1 ≤ 2*N := by dsimp [n,N]; push_cast; linarith [Nat.cast_nonneg (α:=ℝ) k]
    have hj := pow_le_pow_left₀ (by positivity) hnN d; rw [mul_pow] at hj
    have htwo : 1 ≤ (2:ℝ)^d := one_le_pow₀ (by norm_num)
    have hk0 : K*N^d ≤ K*((2:ℝ)^d*N^d) := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (zero_le_one.trans hd) htwo) hK
    apply hm.trans
    apply (add_le_add (hHist k) (hHist n)).trans
    change K*N^d + _ ≤ _; nlinarith only [hk0,mul_le_mul_of_nonneg_left hj hK]
  let P := 2*(n:ℝ)+1
  have hP : 1 ≤ P := by dsimp [P]; linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hP2 : P^q ≤ 9*N^2 := by
    have hf : P ≤ 3*N := by dsimp [P,n,N]; push_cast; linarith [Nat.cast_nonneg (α:=ℝ) k]
    calc
      _ ≤ P^(2:ℝ) := Real.rpow_le_rpow_of_exponent_le hP (by norm_num [delayedCostQ] at hq'; linarith)
      _ = P^2 := Real.rpow_two _
      _ ≤ (3*N)^2 := pow_le_pow_left₀ (zero_le_one.trans hP) hf _
      _ = _ := by ring
  have hedec : U^(tinyAlpha/2) ≤ delayedMomentDecay^(k/2) := by
    have heq : U^(tinyAlpha/2) = delayedMomentDecay^l := by
      dsimp [U,delayedMomentDecay]; rw [← Real.rpow_natCast_mul (by norm_num : 0 ≤ exteriorTau),
        ← Real.rpow_mul_natCast (by norm_num : 0 ≤ exteriorTau),mul_comm]
    rw [heq]; exact pow_le_pow_of_le_one delayedMomentDecay_mem.1.le delayedMomentDecay_mem.2.le (by dsimp [l,n]; omega)
  have heI : Integrable (fun t => 1 + reciprocalBlockX k m t^2/U) μ := (integrable_const _).add (hxI.div_const _)
  have hsumI : Integrable (fun t => 1+reciprocalBlockX k m t^2/U+delayedHistoryMax k t^delayedHistoryP) μ := heI.add htmax
  have hcostI : Integrable (fun t => absoluteRecipCost k t^q) μ :=
    (((continuousOn_absoluteCost ha hb k).rpow_const (fun _ _ => Or.inr (zero_le_one.trans hq))).intervalIntegrable_of_Icc hab).1
  calc
    _ ≤ ∫ t, (P^q * U^(tinyAlpha/2))*(1+reciprocalBlockX k m t^2/U+delayedHistoryMax k t^delayedHistoryP) ∂μ := by
      apply integral_mono_ae hcostI (hsumI.const_mul _)
      filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioc a b) measurableSet_Ioc] with t ht
      exact absoluteRecipCost_holder hq hq' hmk (ha.trans ht.1) (ht.2.trans hb) hU
    _ ≤ (9*N^2*delayedMomentDecay^(k/2))*(J*N^d) := by
      rw [integral_const_mul,integral_add heI htmax,integral_add (integrable_const _) (hxI.div_const _),integral_div,
        integral_const, smul_eq_mul,mul_one]
      rw [show μ.real Set.univ = V from measureReal_restrict_apply_univ _]
      have hj' : V + (∫ t,reciprocalBlockX k m t^2 ∂μ)/U + ∫ t,delayedHistoryMax k t^delayedHistoryP ∂μ ≤ J*N^d := by
        dsimp [J]; nlinarith only [hXbound,hmt,le_mul_of_one_le_right hV hd,
          le_mul_of_one_le_right (div_nonneg hH (by norm_num : 0≤exteriorTau)) hd,hd]
      exact (mul_le_mul_of_nonneg_left hj' (by positivity)).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul hP2 hedec (by positivity) (by positivity)) (by positivity))
    _ = _ := by change _ = (9*J)*N^(d+2)*_; rw [pow_add]; ring

/-- The unnormalized real Lq norms of the absolute reciprocal variations are summable,
including both the first moment and the delayed endpoint. -/
theorem delayed_absolute_cost_summable {a b H q : ℝ} (ha : 1/2 < a) (hab : a ≤ b) (hb : b ≤ 1)
    (hH : 0 ≤ H) (hX : exteriorDifferenceMomentInput a b H) (hT : delayedHistoryMomentInput a b)
    (hq : 1 ≤ q) (hq' : q ≤ delayedCostQ) :
    Summable (fun k : ℕ => (∫ t in Ioc a b, absoluteRecipCost k t^q)^(1/q)) := by
  obtain ⟨A,hA,d,hd⟩ := delayed_absolute_cost_decay ha hab hb hH hX hT hq hq'
  let v := 1/q
  have hq₀ := zero_lt_one.trans_le hq
  have hv : 0 < v := div_pos zero_lt_one hq₀
  have hv' : v ≤ 1 := (div_le_one hq₀).mpr hq
  let η := delayedMomentDecay^v
  have hη : 0 < η := Real.rpow_pos_of_pos delayedMomentDecay_mem.1 _
  have hη' : η < 1 := Real.rpow_lt_one delayedMomentDecay_mem.1.le delayedMomentDecay_mem.2 hv
  apply ((summable_poly_half_geometric d hη hη').mul_left (A^v)).of_norm_bounded_eventually_nat
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hI : 0 ≤ ∫ t in Ioc a b, absoluteRecipCost k t^q :=
    integral_nonneg (fun t => Real.rpow_nonneg (absoluteCost_nonneg k t) _)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hI _)]
  have hpoly : 1 ≤ ((k:ℝ)+1)^d := one_le_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) k])
  have heq : (delayedMomentDecay^(k/2))^v = η^(k/2) := by
    dsimp [η]; rw [← Real.rpow_natCast_mul delayedMomentDecay_mem.1.le,
      ← Real.rpow_mul_natCast delayedMomentDecay_mem.1.le,mul_comm]
  calc
    _ ≤ (A*((k:ℝ)+1)^d*delayedMomentDecay^(k/2))^v :=
      Real.rpow_le_rpow hI (hd k hk) hv.le
    _ = A^v*((((k:ℝ)+1)^d)^v)*η^(k/2) := by
      rw [Real.mul_rpow (by positivity) (pow_nonneg delayedMomentDecay_mem.1.le _),
        Real.mul_rpow hA.le (zero_le_one.trans hpoly),heq]
    _ ≤ A^v*(((k:ℝ)+1)^d*η^(k/2)) := by
      rw [← mul_assoc]; gcongr
      simpa using (Real.rpow_le_rpow_of_exponent_le hpoly hv')

/-- The one-sided actual costs on compact exterior intervals are summable under the
delayed history moment and the relative square estimate. -/
theorem summable_recipCost_of_delayed_history {a b H : ℝ} (ha : 1/2 < a) (hab : a ≤ b) (hb : b ≤ 1)
    (hH : 0 ≤ H) (hX : exteriorDifferenceMomentInput a b H) (hT : delayedHistoryMomentInput a b) :
    Summable (fun k : ℕ => ∫ t in a..b, recipCost t k) := by
  have hs : Summable (fun k : ℕ => ∫ t in Ioc a b, absoluteRecipCost k t) := by
    simpa using delayed_absolute_cost_summable ha hab hb hH hX hT (q:=1) le_rfl (by norm_num [delayedCostQ])
  apply Summable.of_nonneg_of_le (fun k => intervalIntegral.integral_nonneg_of_forall hab (fun t => recipCost_nonneg t k)) _ hs
  intro k
  rw [intervalIntegral.integral_of_le hab]
  apply integral_mono (intervalIntegrable_recipCost k ha hab hb).1 ((continuousOn_absoluteCost ha hb k).intervalIntegrable_of_Icc hab).1
  intro t
  exact mul_le_mul_of_nonneg_left (max_le (le_abs_self _) (abs_nonneg _)) (zero_le_one.trans (energy_ge_one _ _))

end Favard
