import Favard.BalancedHistoryEndpointCore
import Favard.BalancedHistoryTransfer
import Favard.BalancedHistoryInverse

/-! Passage from the two endpoint zones to the actual history moment. -/
noncomputable section
open Set MeasureTheory
namespace Favard.BalancedSchedule

/-- The pointwise lower-run estimate at the final archive index, simultaneously
for all possible original restart depths in a given layer. -/
def layerRunInput (a b rho : ℝ) (ls : List Layer) (d : ℕ) (C W : ℝ) : Prop :=
  ∀ (n : ℕ) (w : ℝ), W ≤ w → ∃ (bad : Fin ls.length → Set ℝ),
    (∀ i, (volume.restrict (Ioc a b)).real (bad i) ≤ C*((n:ℝ)+1)^d*Real.exp (-w)) ∧
    ∀ (i : Fin ls.length) (t : ℝ), t ∈ Ioc a b → t ∉ bad i →
      (ls[i].left=0 ∨ threshold rho w ls[i].left < exteriorT (prefixIndex n w) t) →
      exteriorT (prefixIndex n w) t ≤ threshold rho w ls[i].right →
      ∀ k ∈ Finset.Icc (prefixIndex n w) n,
        Real.exp (-(lastLong ls[i]/(1000000000:ℝ))*w) ≤
          historyR (List.replicate k 192) 192 (n-k) t

theorem layerRestartInput_of_runs {a b rho C W : ℝ} {ls : List Layer} {d : ℕ}
    (ha : 1/2 < a) (hb : b ≤ 1) (h : layerRunInput a b rho ls d C W) :
    layerRestartInput a b rho ls d C W := by
  intro n w hw
  obtain ⟨bad,hbad,hruns⟩ := h n w hw
  refine ⟨bad,hbad,?_⟩
  intro i t ht hgood hlo hhi k hk
  have htl := ha.trans ht.1
  have htu := ht.2.trans hb
  have h := hruns i t ht hgood hlo hhi k hk
  rw [historyR_original (Finset.mem_Icc.mp hk).2 htl.le htu] at h
  have hd := energyIncrement_pos k htl htu
  have hn := energyIncrement_pos n htl htu
  have hr := (inv_le_inv₀ (div_pos hn hd) (Real.exp_pos _)).mpr h
  rw [inv_div,← Real.exp_neg] at hr
  simpa only [exteriorQ,neg_mul,neg_neg] using hr

/-- A spatial inverse fifth bound and the schedule's pointwise lower runs
suffice for the polynomial actual-rate moment on a complete zone. -/
theorem historyMoment_of_spatial_and_runs {a b rho C W : ℝ} {ls : List Layer} {z : Zone} {d : ℕ}
    (ha : 1/2 < a) (hab : a ≤ b) (hb : b ≤ 1) (hrho : 1 ≤ rho) (hC : 0 ≤ C)
    (hp : checkPartition 0 ls = true) (hc : ∀ i : Fin ls.length, finalCostChecked z ls[i])
    (hlog : Real.log rho ≤ (z.logRho:ℝ)/Q)
    (hsp : ∀ r ∈ Ioo (0:ℝ) 1, ∃ H ≥ 0, ∀ s ∈ Icc (a/(1+a)) (b/(1+b)), ∀ n : ℕ,
      (∫ x in Icc (-1+r) (1-r), (relativeProfile n s x)⁻¹^5) ≤ H*rho^n)
    (hRun : layerRunInput a b rho ls d C W) : delayedHistoryMomentInput a b := by
  obtain ⟨E,hE,e,hfifth⟩ := history_inverse_moment_of_spatial 5 ha hab hb hrho hsp
  let C' := C+E
  let d' := max d e
  have hmono (n k : ℕ) (hk : k ≤ d') :
      ((n:ℝ)+1)^k ≤ ((n:ℝ)+1)^d' :=
    pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α:=ℝ) n]) hk
  have hC' : 0 ≤ C' := add_nonneg hC hE.le
  apply balancedHistory_moment_of_tail ha hab hb
  apply historyTail_of_restarts (z:=z) (C:=C') (d:=d') (W:=W) ha hab hb hrho hC' hp hc hlog
  · intro n
    exact (hfifth n).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul (le_add_of_nonneg_left hC) (hmono n e (le_max_right _ _)) (by positivity) hC')
      (pow_nonneg (zero_le_one.trans hrho) _))
  · apply layerRestartInput_of_runs ha hb
    intro n w hw
    obtain ⟨bad,hbad,hr⟩ := hRun n w hw
    refine ⟨bad,fun i => (hbad i).trans ?_,hr⟩
    exact mul_le_mul_of_nonneg_right (mul_le_mul (le_add_of_nonneg_right hE.le)
      (hmono n d (le_max_left _ _)) (by positivity) hC') (Real.exp_pos _).le

theorem historyMoment_append {a b c : ℝ} (ha : 1/2 < a) (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ 1)
    (h₁ : delayedHistoryMomentInput a b) (h₂ : delayedHistoryMomentInput b c) :
    delayedHistoryMomentInput a c := by
  obtain ⟨K,hK,d,hd⟩ := h₁
  obtain ⟨L,hL,e,he⟩ := h₂
  refine ⟨K+L,add_nonneg hK hL,max d e,?_⟩
  intro n
  let F (t : ℝ) := exteriorT n t^delayedHistoryP
  have hcont : ContinuousOn F (Icc a c) :=
    (exteriorT_continuousOn ha hc n).rpow_const (fun _ _ => Or.inr (by norm_num [delayedHistoryP]))
  have hI₁ : IntegrableOn F (Ioc a b) :=
    ((hcont.mono (Icc_subset_Icc le_rfl hbc)).intervalIntegrable_of_Icc hab).1
  have hI₂ : IntegrableOn F (Ioc b c) :=
    ((hcont.mono (Icc_subset_Icc hab le_rfl)).intervalIntegrable_of_Icc hbc).1
  have hN : 1 ≤ (n:ℝ)+1 := by linarith [Nat.cast_nonneg (α:=ℝ) n]
  change (∫ t in Ioc a c, F t) ≤ _
  rw [← Ioc_union_Ioc_eq_Ioc hab hbc,
    setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hI₁ hI₂]
  have hD := pow_le_pow_right₀ hN (le_max_left d e)
  have hE := pow_le_pow_right₀ hN (le_max_right d e)
  exact (add_le_add ((hd n).trans (mul_le_mul_of_nonneg_left hD hK))
    ((he n).trans (mul_le_mul_of_nonneg_left hE hL))).trans_eq (by ring)

end Favard.BalancedSchedule
