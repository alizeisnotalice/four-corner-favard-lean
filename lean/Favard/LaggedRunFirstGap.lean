import Favard.LaggedRunLayerLines
import Favard.LaggedRunSchedule
import Favard.LaggedFirstGapFifth
import Favard.LaggedFirstGapSpatialVerified

/-! Assembly of the delayed first-gap lower runs from the shared late increment estimates. -/
noncomputable section
open MeasureTheory Set Finset
namespace Favard

/-- The two kinds of late increment estimates needed by the actual archived induction. -/
def laggedAssemblyIncrements (n : ℕ) (w t C : ℝ) : Prop :=
  (∀ (i : ℕ), i ≤ 192 → ∀ (P : List ℝ) (k : ℕ), laggedShortPrefix 192 P → laggedHistoryBeta*w ≤ P.length →
    P.length+k+1 ≤ n → k ≤ P.length →
    |laggedRunR P (i:ℝ) (k+1) t-laggedRunR P (i:ℝ) k t| ≤ C*Real.exp (w/2-LaggedSchedule.d i*k)) ∧
  (∀ (h : Fin 4) (P : List ℝ) (k : ℕ), laggedShortPrefix 192 P → laggedHistoryBeta*w ≤ P.length →
    P.length+k+1 ≤ n →
    let δ := (LaggedSchedule.opponents[h.val]!.d:ℝ)/BalancedSchedule.Q
    let ν := (LaggedSchedule.nu h.val:ℝ)/BalancedSchedule.Q
    let F := laggedRunR P (-(BalancedSchedule.magnitude h.val:ℝ))
    |F (k+1) t-F k t| ≤ C*Real.exp (if k ≤ P.length then w/2-δ*k else (w-(δ+ν)*P.length-(δ-ν)*k)/2))

def laggedAssemblyLateInput : Prop :=
  ∃ C H : ℝ, 0 ≤ C ∧ 0 ≤ H ∧ ∃ d : ℕ, ∀ (n : ℕ) (w : ℝ), 1 ≤ w →
    ∃ bad : Set ℝ, laggedFirstGapVolume.real bad ≤ H*((n:ℝ)+1)^d*Real.exp (-w) ∧
      ∀ t ∈ Ioc laggedFirstGapLeft laggedFirstGapRight, t ∉ bad → laggedAssemblyIncrements n w t C

private theorem laggedUniformCapPrefactor_pos {A C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C) :
    0 < laggedUniformCapPrefactor A C := by
  unfold laggedUniformCapPrefactor
  exact zero_lt_one.trans_le (le_add_of_nonneg_right
    (sum_nonneg fun p _ => sum_nonneg fun h _ => sum_nonneg fun side _ => laggedCapPrefactor_nonneg hA hC p h side))

private theorem laggedArchived_pointwise (p : Fin 6) (n : ℕ) {w t A C : ℝ}
    (hw : 1 ≤ w) (hA : 1 ≤ A) (hC : 0 ≤ C)
    (hline : laggedLayerLinesGood p n w t A) (hinc : laggedAssemblyIncrements n w t C) :
    LaggedLowerPointwise (laggedArchivedCosts p) 192 n w t (laggedUniformCapPrefactor A C) C := by
  have hw₀ : 0 ≤ w := zero_le_one.trans hw
  have hA₀ : 0 ≤ A := zero_le_one.trans hA
  have hsize (P : List ℝ) (hP : laggedHistoryBeta*w ≤ P.length) : 1 ≤ P.length := by
    have hβ : (1:ℝ) ≤ laggedHistoryBeta := by norm_num [laggedHistoryBeta]
    have h : (1:ℝ) ≤ P.length := hw.trans ((le_mul_of_one_le_left hw₀ hβ).trans hP)
    exact_mod_cast h
  have hj (P : List ℝ) (hP : laggedHistoryBeta*w ≤ P.length) : laggedEarlyPrefix n w ≤ P.length :=
    (min_le_right _ _).trans (Nat.ceil_le.mpr hP)
  have hOpp (i : ℕ) (hi : i ≤ 192) (hi₀ : 0 < i) (side : Bool) (P : List ℝ) (b : ℕ)
      (hs : laggedShortPrefix 192 P) (hm : laggedHistoryBeta*w ≤ P.length)
      (hn : P.length+b ≤ n) (hmode : b ≤ P.length ∨ side = true) :
      laggedRunR P (LaggedSchedule.opponent p i side) b t ≤
        laggedUniformCapPrefactor A C*Real.exp (LaggedSchedule.cap p i side*w) := by
    let op : Fin 4 := ⟨LaggedSchedule.opponentIndex p i side, LaggedSchedule.opponentIndex_lt p hi hi₀ side⟩
    exact laggedArchived_opponent_from_lines p hi hi₀ side P b hA₀ hC hw₀ hm hmode
      (hline op side P b hs (hsize P hm) (hj P hm) hn) (fun k hk => hinc.2 op P k hs hm (by omega))
  exact ⟨hinc.1,
    fun i hi hi₀ P b hs hm hn hb => hOpp i hi hi₀ false P b hs hm hn (Or.inl hb),
    fun i hi hi₀ P b hs hm hn => hOpp i hi hi₀ true P b (laggedOriginalPrefix_short _ hs) hm hn (Or.inr rfl)⟩

/-- All archived costs are used with the actual finite-word ratios. -/
theorem laggedFirstGapLowerRuns_of_late (hlate : laggedAssemblyLateInput) : laggedFirstGapLowerRuns := by
  obtain ⟨K,hK,e,hfifth⟩ := laggedFirstGap_fifth_verified
  obtain ⟨A,hA,G,hG,d,hline⟩ := laggedLayerLines_of_fifth hK.le hfifth
  obtain ⟨C,H,hC,hH,f,hinc⟩ := hlate
  apply laggedFirstGapLowerRuns_of_archived_pointwise (laggedUniformCapPrefactor_pos (zero_le_one.trans hA) hC)
    hC (add_nonneg hG hH) (W:=1) (d:=max d f)
  intro n w hw
  choose B hB hgood using fun p => hline p n w (zero_lt_one.trans_le hw)
  obtain ⟨E,hE,hgoodE⟩ := hinc n w hw
  refine ⟨fun p => B p ∪ E, ?_,?_⟩
  · intro p
    have hx : 1 ≤ (n:ℝ)+1 := by linarith only [Nat.cast_nonneg (α:=ℝ) n]
    have hd := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (le_max_left d f)) hG) (Real.exp_pos (-w)).le
    have hf := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (le_max_right d f)) hH) (Real.exp_pos (-w)).le
    refine (measureReal_union_le _ _).trans ((add_le_add ((hB p).trans hd) (hE.trans hf)).trans_eq ?_)
    ring
  · intro p t ht hbad hlo _
    have htB : t ∉ B p := fun hb => hbad (Or.inl hb)
    have htE : t ∉ E := fun he => hbad (Or.inr he)
    exact laggedArchived_pointwise p n hw hA hC (hgood p t ⟨ht,hlo⟩ htB) (hgoodE t ht htE)

theorem laggedFirstGap_moment_of_late (hlate : laggedAssemblyLateInput) :
    delayedHistoryMomentInput laggedFirstGapLeft laggedFirstGapRight :=
  laggedFirstGap_moment_of_runs (laggedFirstGapLowerRuns_of_late hlate)

end Favard
