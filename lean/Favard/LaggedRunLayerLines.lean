import Favard.LaggedRunPositiveHistory
import Favard.LaggedRunPositiveRows
import Favard.LaggedRunInduction
import Favard.LaggedScheduleInductionInputs
import Favard.LaggedScheduleEndpoint
import Favard.LaggedSelectedSpatialMoments

/-! A polynomial-size union of the selected positive ratio violations for the six layers. -/
noncomputable section
open MeasureTheory Set Finset
namespace Favard
open LaggedSchedule

abbrev laggedPolicyOrder (p : Fin 6) (h : Fin 4) (side : Bool) : ℕ := policy (layerData p) h.val side

private def laggedScheduledRatioBad (p : Fin 6) (h : Fin 4) (side : Bool)
    (n : ℕ) (w : ℝ) (P : List ℝ) (b : ℕ) : Set ℝ :=
  if laggedPolicyOrder p h side = 0 then ∅ else
    laggedPositiveHistoryBad n (laggedHistoryLeft p) (laggedPolicyOrder p h side) b w
      (-(BalancedSchedule.magnitude h.val:ℝ)) (laggedPolicyRho h.val (laggedPolicyOrder p h side)) P

private theorem laggedScheduledRatioBad_bound (p : Fin 6) (h : Fin 4) (side : Bool)
    {K : ℝ} {e : ℕ} (hK : 0 ≤ K)
    (hfifth : ∀ j : ℕ, (∫ t in Ioc laggedFirstGapLeft laggedFirstGapRight, exteriorT j t^5) ≤
      K*((j:ℝ)+1)^e*laggedHistoryRho^j) :
    ∃ A ≥ (0:ℝ), ∃ d : ℕ, ∀ (n : ℕ) (w : ℝ), 0 < w →
      ∀ (P : List ℝ), 1 ≤ P.length → laggedEarlyPrefix n w ≤ P.length →
      (∀ h ∈ P, 0 ≤ h ∧ h ≤ 192) → ∀ b ≤ n,
      laggedFirstGapVolume.real (laggedScheduledRatioBad p h side n w P b) ≤ A*((n:ℝ)+1)^d*Real.exp (-w) := by
  let r := laggedPolicyOrder p h side
  by_cases hc : r = 0
  · exact ⟨0,le_rfl,0,fun n w _ P _ _ _ b _ => by simp [laggedScheduledRatioBad,hc,← show r = laggedPolicyOrder p h side from rfl]⟩
  · obtain ⟨hρ,C,_,hm⟩ := laggedSelectedMoment_cert p h side hc
    have hr : 0 < r := Nat.pos_of_ne_zero hc
    obtain ⟨A,hA,d,hbound⟩ := laggedPositiveHistoryBad_bound hr hm hρ hK hfifth
    refine ⟨A,hA,d,?_⟩
    intro n w hw P hP₀ hj hP b hb
    rw [laggedScheduledRatioBad,ite_eq_right (show laggedPolicyOrder p h side ≠ 0 from hc)]
    exact hbound n (laggedHistoryLeft p) w hw P hP₀ hj hP b hb

private theorem laggedUniformScheduledRatioBad_bound {K : ℝ} {e : ℕ} (hK : 0 ≤ K)
    (hfifth : ∀ j : ℕ, (∫ t in Ioc laggedFirstGapLeft laggedFirstGapRight, exteriorT j t^5) ≤
      K*((j:ℝ)+1)^e*laggedHistoryRho^j) :
    ∃ A ≥ (0:ℝ), ∃ d : ℕ, ∀ (p : Fin 6) (h : Fin 4) (side : Bool) (n : ℕ) (w : ℝ), 0 < w →
      ∀ (P : List ℝ), 1 ≤ P.length → laggedEarlyPrefix n w ≤ P.length →
      (∀ h ∈ P, 0 ≤ h ∧ h ≤ 192) → ∀ b ≤ n,
      laggedFirstGapVolume.real (laggedScheduledRatioBad p h side n w P b) ≤ A*((n:ℝ)+1)^d*Real.exp (-w) := by
  let F := Fin 6 × Fin 4 × Bool
  choose A hA d H using fun i : F => laggedScheduledRatioBad_bound i.1 i.2.1 i.2.2 hK hfifth
  let A' := ∑ i, A i
  let d' := univ.sup d
  refine ⟨A',sum_nonneg fun i _ => hA i,d',?_⟩
  intro p h side n w hw P hP₀ hj hP b hb
  let i : F := (p,h,side)
  have hAi : A i ≤ A' := single_le_sum (fun j _ => hA j) (mem_univ i)
  have hdi : d i ≤ d' := Finset.le_sup (f:=d) (mem_univ i)
  exact (H i n w hw P hP₀ hj hP b hb).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul hAi (pow_le_pow_right₀ (by linarith only [Nat.cast_nonneg (α:=ℝ) n]) hdi)
      (by positivity) (sum_nonneg fun i _ => hA i)) (Real.exp_pos _).le)

private abbrev LaggedLineKey (n : ℕ) := Fin (n+1) × Fin (n+1) × Fin 193 × Fin (n+1) × Fin 4 × Bool

private def LaggedLineKey.prefix {n : ℕ} (q : LaggedLineKey n) : List ℝ :=
  List.replicate q.1 192 ++ List.replicate q.2.1 (q.2.2.1.val:ℝ)

private abbrev LaggedLineKey.suffix {n : ℕ} (q : LaggedLineKey n) : ℕ := q.2.2.2.1.val
private abbrev LaggedLineKey.opponent {n : ℕ} (q : LaggedLineKey n) : Fin 4 := q.2.2.2.2.1
private abbrev LaggedLineKey.side {n : ℕ} (q : LaggedLineKey n) : Bool := q.2.2.2.2.2

def laggedLayerLinesGood (p : Fin 6) (n : ℕ) (w t A : ℝ) : Prop :=
  ∀ (h : Fin 4) (side : Bool) (P : List ℝ) (b : ℕ), laggedShortPrefix 192 P →
    1 ≤ P.length → laggedEarlyPrefix n w ≤ P.length → P.length+b ≤ n →
    laggedSelectedLine p h side (fun k => laggedRunR P (-(BalancedSchedule.magnitude h.val:ℝ)) k t) b A w

theorem laggedLayerLines_of_fifth {K : ℝ} {e : ℕ} (hK : 0 ≤ K)
    (hfifth : ∀ j : ℕ, (∫ t in Ioc laggedFirstGapLeft laggedFirstGapRight, exteriorT j t^5) ≤
      K*((j:ℝ)+1)^e*laggedHistoryRho^j) :
    ∃ A ≥ (1:ℝ), ∃ G ≥ (0:ℝ), ∃ d : ℕ, ∀ (p : Fin 6) (n : ℕ) (w : ℝ), 0 < w →
      ∃ bad : Set ℝ, laggedFirstGapVolume.real bad ≤ G*((n:ℝ)+1)^d*Real.exp (-w) ∧
        ∀ t ∈ laggedEarlyEvent n w (laggedHistoryLeft p), t ∉ bad → laggedLayerLinesGood p n w t A := by
  obtain ⟨D,hD,d,hbound⟩ := laggedUniformScheduledRatioBad_bound hK hfifth
  obtain ⟨A,hA,hdet⟩ := laggedScheduled_deterministic_line
  refine ⟨A,hA,1544*D,by positivity,d+3,?_⟩
  intro p n w hw
  let J := laggedEarlyPrefix n w
  let bad (q : LaggedLineKey n) :=
    if 1 ≤ q.prefix.length ∧ J ≤ q.prefix.length then
      laggedScheduledRatioBad p q.opponent q.side n w q.prefix q.suffix else ∅
  have hfinite (q : LaggedLineKey n) :
      laggedFirstGapVolume.real (bad q) ≤ D*((n:ℝ)+1)^d*Real.exp (-w) := by
    unfold bad
    split_ifs with hq
    · exact hbound p q.opponent q.side n w hw q.prefix hq.1 hq.2
        (laggedShortPrefix_positive le_rfl ⟨q.1,q.2.1,q.2.2.1,by omega,rfl⟩) q.suffix (Nat.le_of_lt_succ q.2.2.2.1.isLt)
    · simpa only [measureReal_empty] using mul_nonneg (mul_nonneg hD (by positivity)) (Real.exp_pos _).le
  refine ⟨⋃ q, bad q, ?_,?_⟩
  · apply (measureReal_iUnion_fintype_le bad).trans
    calc
      _ ≤ ∑ _q : LaggedLineKey n, D*((n:ℝ)+1)^d*Real.exp (-w) := sum_le_sum fun q _ => hfinite q
      _ = _ := by
        simp only [LaggedLineKey,sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,
          nsmul_eq_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,pow_add]
        ring
  · intro t ht hbad h side P b hP hm hJ hn
    have htc := Ioc_subset_Icc_self ht.1
    constructor
    · intro _ k _
      exact hdet h P (laggedShortPrefix_positive le_rfl hP) k t htc
    · intro _ hlo _ k hk
      have hcode : laggedPolicyOrder p h side ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0 < 4) hlo)
      have hsmall : k ≤ n := by omega
      obtain ⟨j,l,i,hi,hP⟩ := hP
      have hlen : P.length = j+l := by simp [hP]
      let q : LaggedLineKey n := (⟨j,by omega⟩,⟨l,by omega⟩,⟨i,by omega⟩,⟨k,by omega⟩,h,side)
      have he : q.prefix = P := hP.symm
      have hq : 1 ≤ q.prefix.length ∧ J ≤ q.prefix.length := by rw [he]; exact ⟨hm,hJ⟩
      have hout : t ∉ laggedPositiveHistoryBad n (laggedHistoryLeft p) (laggedPolicyOrder p h side) k w
          (-(BalancedSchedule.magnitude h.val:ℝ)) (laggedPolicyRho h.val (laggedPolicyOrder p h side)) P := by
        intro hb
        have hb' : t ∈ bad q := by
          change t ∈ (if 1 ≤ q.prefix.length ∧ J ≤ q.prefix.length then _ else ∅)
          rw [ite_eq_left hq]
          change t ∈ laggedScheduledRatioBad p h side n w q.prefix k
          rw [he,laggedScheduledRatioBad,ite_eq_right hcode]
          exact hb
        exact hbad (mem_iUnion.mpr ⟨q,hb'⟩)
      have hle := le_of_not_gt (fun hb => hout ⟨ht,hb⟩)
      rw [← (layerData_matches_history p).1] at hle
      exact hle.trans (le_mul_of_one_le_left (by positivity) hA)

end Favard
