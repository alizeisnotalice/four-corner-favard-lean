import Favard.BalancedHistoryAdvance
import Favard.BalancedHistoryEntries
import Favard.BalancedHistoryInduction
import Favard.BalancedHistoryEndpoint

/-! Interpret every checked row of a layer as a valid lower-induction schedule. -/
noncomputable section
namespace Favard.BalancedSchedule

def archivedStage (l : Layer) (i : ℕ) : Stage := l.stages[i]?.getD ⟨3,3,0,0⟩

def archivedCosts (z : Zone) (l : Layer) (caps : Array (ℕ × ℕ)) : LowerCosts where
  eta := (z.eta:ℝ)/Q
  decay i := (laws[i]!.d:ℝ)/Q
  short i := ((archivedStage l i).short:ℝ)/1000000000
  long i := ((archivedStage l i).long:ℝ)/1000000000
  shortOpp i := advanceOpponent (archivedStage l i).shortOpp
  longOpp i := advanceOpponent (archivedStage l i).longOpp
  shortAlpha i := advanceAlpha i (archivedStage l i).shortOpp
  longAlpha i := advanceAlpha i (archivedStage l i).longOpp
  shortCap i := (caps[(archivedStage l i).shortOpp]!.1:ℝ)/Q
  longCap i := (caps[(archivedStage l i).longOpp]!.2:ℝ)/Q

private theorem archiveStages_length {z : Zone} {l : Layer} {caps : Array (ℕ × ℕ)}
    (h : checkStages opponents caps z l 0 default 0 0 laws l.stages = true) :
    l.stages.length = 193 := by
  have ht := terminal_of_checkStages h
  simp only [endpointTest, Bool.and_eq_true, beq_iff_eq, Nat.zero_add] at ht
  exact ht.1.1

private theorem gridLaw_get {i : ℕ} (hi : i ≤ 192) : laws[i]? = some laws[i]! := by
  have hlen : laws.length = 193 := rfl
  have h : i < laws.length := by omega
  rw [List.getElem?_eq_getElem h, getElem!_pos laws i h]

private theorem archiveStage_get {l : Layer} {i : ℕ} (hi : i < l.stages.length) :
    l.stages[i]? = some (archivedStage l i) := by
  simp only [archivedStage,List.getElem?_eq_getElem hi,Option.getD_some]

private theorem archiveRow_zero {z : Zone} {l : Layer} {caps : Array (ℕ × ℕ)}
    (h : checkStages opponents caps z l 0 default 0 0 laws l.stages = true) :
    0 < laws[0]!.d ∧
      stageTest opponents caps z 0 default 0 0 laws[0]! (archivedStage l 0) = true := by
  have hl := archiveStages_length h
  have hrow := checkStages_at h (gridLaw_get (by decide : 0 ≤ 192))
    (archiveStage_get (l:=l) (i:=0) (by omega))
  simpa only [previousEntry,Nat.zero_add] using hrow

private theorem archiveRow_positive {z : Zone} {l : Layer} {caps : Array (ℕ × ℕ)}
    (h : checkStages opponents caps z l 0 default 0 0 laws l.stages = true)
    {i : ℕ} (hi : i ≤ 192) (hip : 0 < i) :
    0 < laws[i]!.d ∧
    stageTest opponents caps z i laws[i-1]!
      ((archivedStage l (i-1)).short*billionth) ((archivedStage l (i-1)).long*billionth)
      laws[i]! (archivedStage l i) = true := by
  have hl := archiveStages_length h
  have hrow := checkStages_at h (gridLaw_get hi) (archiveStage_get (l:=l) (i:=i) (by omega))
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hip.ne'
  have hprev₁ := gridLaw_get (show j ≤ 192 by omega)
  have hprev₂ := archiveStage_get (l:=l) (i:=j) (by omega)
  simpa only [previousEntry,Nat.zero_add,Nat.succ_sub_one,hprev₁,hprev₂,
    Option.map_some,Option.getD_some,id_eq] using hrow

private theorem archive_scale (n : ℕ) :
    ((n*billionth:Nat):ℝ)/Q = (n:ℝ)/1000000000 := by
  push_cast
  norm_num [Q,billionth]
  ring

theorem archivedCosts_valid {z : Zone} {l : Layer} {caps : Array (ℕ × ℕ)}
    (hc : checkStages opponents caps z l 0 default 0 0 laws l.stages = true) :
    (archivedCosts z l caps).Valid 192 := by
  let costs := archivedCosts z l caps
  have hd (i : ℕ) (hi : i ≤ 192) : 0 < laws[i]!.d := by
    by_cases h : i=0
    · subst i
      exact (archiveRow_zero hc).1
    · exact (archiveRow_positive hc hi (Nat.pos_of_ne_zero h)).1
  have hNext (i : ℕ) (hi : i ≤ 192) (hip : 0 < i) :
      let st := archivedStage l i
      let prev := archivedStage l (i-1)
      (st.shortOpp < 4 ∧ st.longOpp < 4) ∧
      checkDirection i st.shortOpp (st.short*billionth) (prev.short*billionth)
        caps[st.shortOpp]!.1 (cutShort (st.short*billionth)) laws[i]!.d laws[i]! laws[i-1]!
        opponents[st.shortOpp]! = true ∧
      checkDirection i st.longOpp (st.long*billionth) (prev.long*billionth)
        caps[st.longOpp]!.2 (cutLong (st.short*billionth) laws[i]!.d) laws[i]!.d laws[i]! laws[i-1]!
        opponents[st.longOpp]! = true := by
    have h := (archiveRow_positive hc hi hip).2
    simp only [stageTest,if_neg hip.ne',Bool.and_eq_true,decide_eq_true_eq] at h
    exact ⟨h.1.1,h.1.2,h.2⟩
  have hlaw (i : ℕ) (hi : i ≤ 192) : LawEncloses laws[i]! (i:ℤ) :=
    gridEnclosures ⟨i,by omega⟩
  have hprev (i : ℕ) (hi : i ≤ 192) (hip : 0 < i) :
      LawEncloses laws[i-1]! ((i:ℤ)-1) := by
    have h := hlaw (i-1) (by omega)
    rwa [Int.ofNat_sub (by omega : 1 ≤ i)] at h
  have hopp (j : ℕ) (hj : j < 4) : LawEncloses opponents[j]! (advanceOpponent j) :=
    opponentEnclosures ⟨j,hj⟩
  have h0 := archiveRow_zero hc
  have hbase := zeroStage_sound h0.1 h0.2
  refine ⟨by dsimp [costs,archivedCosts]; positivity,
    fun i hi => div_pos (by exact_mod_cast hd i hi) (by norm_num [Q]),
    fun i _ => by dsimp [costs,archivedCosts]; positivity,
    hbase.1,hbase.2,?_,?_⟩
  · intro i hi hip
    have hrow := hNext i hi hip
    have h := advanceVerified hip (hd i hi) hrow.2.1
      (hlaw i hi) (hprev i hi hip) (hopp _ hrow.1.1)
    rcases h with ⟨⟨ha,hbal⟩,hδ,hind⟩
    refine ⟨ha,hbal,hδ,?_⟩
    simpa only [costs,archivedCosts,LowerCosts.b,stageDiscrepancy,cutShort_real _ (hd i hi),archive_scale] using hind
  · intro i hi hip
    have hrow := hNext i hi hip
    have h := advanceVerified hip (hd i hi) hrow.2.2
      (hlaw i hi) (hprev i hi hip) (hopp _ hrow.1.2)
    rcases h with ⟨⟨ha,hbal⟩,hδ,hind⟩
    refine ⟨ha,hbal,hδ,?_⟩
    simpa only [costs,archivedCosts,LowerCosts.b,LowerCosts.B,stageDiscrepancy,
      cutLong_real _ (hd i hi),archive_scale] using hind

/-- Each checked layer supplies a valid real schedule and has the recorded
final long cost. The selected cap array is the one used by the checker. -/
theorem archiveLayer_costs {z : Zone} {l : Layer}
    (h : checkLayer laws opponents momentLogs z l = true) :
    ∃ caps, (archivedCosts z l caps).Valid 192 ∧
      (archivedCosts z l caps).long 192 = (lastLong l:ℝ)/1000000000 := by
  obtain ⟨caps,hc⟩ := checkLayer_exists_stages h
  refine ⟨caps,archivedCosts_valid hc,?_⟩
  have hl := archiveStages_length hc
  have hk : 192 < l.stages.length := by omega
  have hindex : l.stages.length-1 = 192 := by omega
  change ((archivedStage l 192).long:ℝ)/1000000000 = (lastLong l:ℝ)/1000000000
  unfold archivedStage lastLong
  rw [List.getLast?_eq_getElem?,hindex,List.getElem?_eq_getElem hk]
  rfl

end Favard.BalancedSchedule
