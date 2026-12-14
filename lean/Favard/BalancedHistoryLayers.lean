import Favard.BalancedHistory

/-! Markov bounds for the exceptional sets and the two finite-run stability arguments
used by the terminal balanced schedule. -/
noncomputable section
open Set MeasureTheory Finset
namespace Favard

/-- On the high-history layer, the fifth moment pays exactly exp(-s*w). -/
theorem balancedHistory_fifth_markov {a b K s w beta rho : ℝ} {j : ℕ}
    (ha : 1/2 < a) (hab : a ≤ b) (hb : b ≤ 1) (hK : 0 ≤ K) (hrho : 1 ≤ rho)
    (hj : (j:ℝ) ≤ beta*w+1)
    (hfifth : (∫ t in Ioc a b, exteriorT j t ^ 5) ≤ K*rho^j) :
    (volume.restrict (Ioc a b)).real
      {t | Real.exp ((s+beta*Real.log rho)*w/5) < exteriorT j t} ≤ K*rho*Real.exp (-s*w) := by
  let μ := volume.restrict (Ioc a b)
  let u := (s+beta*Real.log rho)*w/5
  have : IsFiniteMeasure μ := by dsimp [μ]; infer_instance
  have hpos (t : ℝ) : 0 ≤ exteriorT j t :=
    div_nonneg (zero_le_one.trans (exteriorHistory_one_le _ _)) (energyIncrement_nonneg _ _)
  have hi : Integrable (fun t => exteriorT j t ^ 5) μ :=
    (((exteriorT_continuousOn ha hb j).pow 5).intervalIntegrable_of_Icc hab).1
  have hm := mul_meas_ge_le_integral_of_nonneg (.of_forall fun t => pow_nonneg (hpos t) 5) hi
    ((Real.exp u)^5)
  have hsub : {t | Real.exp u < exteriorT j t} ⊆ {t | Real.exp u ^ 5 ≤ exteriorT j t ^ 5} :=
    fun t ht => pow_le_pow_left₀ (Real.exp_pos _).le ht.le _
  have hr : rho^j ≤ Real.exp ((beta*w+1)*Real.log rho) := by
    calc
      rho^j = Real.exp ((j:ℝ)*Real.log rho) := by rw [Real.exp_nat_mul,Real.exp_log (by linarith)]
      _ ≤ _ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hj (Real.log_nonneg hrho))
  have hfactor : K*rho*Real.exp (-s*w)*(Real.exp u)^5 = K*Real.exp ((beta*w+1)*Real.log rho) := by
    rw [← Real.exp_nat_mul, ← Real.exp_log (x:=rho) (by linarith)]
    simp only [Real.log_exp]
    rw [mul_assoc K, mul_assoc K, ← Real.exp_add, ← Real.exp_add]
    congr 2
    dsimp [u]
    ring
  apply (mul_le_mul_iff_left₀ (by positivity : 0 < (Real.exp u)^5)).mp
  rw [hfactor,mul_comm (μ.real _) _]
  exact (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (by positivity)).trans
    (hm.trans (hfifth.trans (mul_le_mul_of_nonneg_left hr hK)))

/-- Markov on a covering layer costs exp(-(1-s)*w) times its size exp(-s*w). -/
theorem balancedHistory_conditional_markov {μ : Measure ℝ} [IsFiniteMeasure μ]
    {F : ℝ → ℝ} {s w v b P : ℝ} {r : ℕ} (hr : 0 < r) (hF : ∀ t, 0 ≤ F t)
    (hI : Integrable (fun t => F t^r) μ)
    (hM : (∫ t, F t^r ∂μ) ≤ P*Real.exp (-s*w+v*r*b)) :
    μ.real {t | Real.exp ((1-s)*w/r + v*b) < F t} ≤ P*Real.exp (-w) := by
  let cut := Real.exp ((1-s)*w/r+v*b)
  have hc : 0 < cut := Real.exp_pos _
  have hsub : {t | cut < F t} ⊆ {t | cut^r ≤ F t^r} :=
    fun t ht => pow_le_pow_left₀ hc.le ht.le _
  have hm := mul_meas_ge_le_integral_of_nonneg (.of_forall fun t => pow_nonneg (hF t) r) hI (cut^r)
  have hr' : (r:ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  have he : P*Real.exp (-s*w+v*r*b)=P*Real.exp (-w)*cut^r := by
    dsimp only [cut]; rw [← Real.exp_nat_mul,mul_assoc P,← Real.exp_add]
    congr 2
    field_simp
    ring
  apply (mul_le_mul_iff_left₀ (pow_pos hc r)).mp
  rw [← he,mul_comm (μ.real _) _]
  exact (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (pow_nonneg hc.le _)).trans (hm.trans hM)

end Favard
