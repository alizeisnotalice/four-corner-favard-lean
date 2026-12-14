import Favard.BalancedHistoryCapsArray
import Favard.BalancedHistoryVerifiedCosts

/-! Extract the selected opposing line and its cap from the accepted archive. -/
namespace Favard.BalancedSchedule

theorem endpointGetBang_eq {α : Type*} [Inhabited α] {xs : Array α} {i : ℕ} {a : α}
    (h : xs[i]? = some a) : xs[i]! = a := by
  obtain ⟨hi,he⟩ := Array.getElem?_eq_some_iff.mp h
  simpa only [getElem!_pos xs i hi] using he

def endpointCode (l : Layer) (i : Fin 4) (long : Bool) : ℕ :=
  if long then l.policies[i.val]!.2 else l.policies[i.val]!.1

def endpointCap (caps : Array (ℕ × ℕ)) (i : Fin 4) (long : Bool) : ℕ :=
  if long then caps[i.val]!.2 else caps[i.val]!.1

private theorem computeLayerCaps_eq_four (z : Zone) (l : Layer) :
    computeLayerCaps opponents momentLogs z l = (do
      guard (opponents.size == 4 && momentLogs.size == 4 && l.policies.size == 4)
      let f := capPair opponents momentLogs z l
      let c₀ ← f 0
      let c₁ ← f 1
      let c₂ ← f 2
      let c₃ ← f 3
      return #[c₀,c₁,c₂,c₃]) := by
  simp only [computeLayerCaps,Std.Legacy.Range.forIn_eq_forIn_range']
  simp only [show List.range' 0 4 1 = [0,1,2,3] by rfl, Std.Legacy.Range.size]
  simp only [List.forIn_cons,List.forIn_nil]
  simp only [capPair,bind_assoc,pure_bind] <;> rfl

private theorem capPair_selected {z : Zone} {l : Layer} {i : Fin 4} {p : ℕ × ℕ}
    (hp : capPair opponents momentLogs z l i.val = some p) (side : Bool) :
    lineCap opponents momentLogs z l.left i.val (endpointCode l i side) side =
      some (if side then p.2 else p.1) := by
  unfold capPair at hp
  cases hpol : l.policies[i.val]? with
  | none => simp [hpol,bind,Option.bind] at hp
  | some c =>
    obtain ⟨sc,lc⟩ := c
    rw [hpol] at hp
    cases hsc : lineCap opponents momentLogs z l.left i.val sc false with
    | none => simp [hsc,bind,Option.bind] at hp
    | some s =>
      cases hlc : lineCap opponents momentLogs z l.left i.val lc true with
      | none => simp [hsc,hlc,bind,Option.bind] at hp
      | some y =>
        have hval : (s,y) = p := Option.some.inj (by simpa [hsc,hlc,bind,Option.bind] using hp)
        have he := endpointGetBang_eq hpol
        subst p
        cases side <;> simp [endpointCode,he,hsc,hlc]

theorem archiveCap_get {z : Zone} {l : Layer} {caps : Array (ℕ × ℕ)}
    (hc : computeLayerCaps opponents momentLogs z l = some caps) (i : Fin 4) (side : Bool) :
    lineCap opponents momentLogs z l.left i.val (endpointCode l i side) side = some (endpointCap caps i side) := by
  rw [computeLayerCaps_eq_four] at hc
  by_cases hsz : (opponents.size == 4 && momentLogs.size == 4 && l.policies.size == 4) = true
  · simp only [hsz,guard,ite_true,bind,Option.pure_def,Option.bind_some] at hc
    cases h₀ : capPair opponents momentLogs z l 0 <;> simp only [h₀,Option.bind_some,Option.bind_none,reduceCtorEq] at hc
    next c₀ =>
      cases h₁ : capPair opponents momentLogs z l 1 <;> simp only [h₁,Option.bind_some,Option.bind_none,reduceCtorEq] at hc
      next c₁ =>
        cases h₂ : capPair opponents momentLogs z l 2 <;> simp only [h₂,Option.bind_some,Option.bind_none,reduceCtorEq] at hc
        next c₂ =>
          cases h₃ : capPair opponents momentLogs z l 3 <;> simp only [h₃,Option.bind_some,Option.bind_none,reduceCtorEq] at hc
          next c₃ =>
            have hcaps : #[c₀,c₁,c₂,c₃] = caps := Option.some.inj hc
            subst caps
            fin_cases i
            · exact capPair_selected h₀ side
            · exact capPair_selected h₁ side
            · exact capPair_selected h₂ side
            · exact capPair_selected h₃ side
  · have : (opponents.size == 4 && momentLogs.size == 4 && l.policies.size == 4) = false := Bool.eq_false_iff.mpr hsz
    simp [this,guard,bind,Option.bind] at hc

private theorem archiveOpponents_lt {z : Zone} {l : Layer} {caps : Array (ℕ × ℕ)}
    (hc : checkStages opponents caps z l 0 default 0 0 laws l.stages = true)
    {i : ℕ} (hi : i ≤ 192) (hi₀ : 0 < i) :
    (archivedStage l i).shortOpp < 4 ∧ (archivedStage l i).longOpp < 4 := by
  have hlen : l.stages.length = 193 := by
    have ht := terminal_of_checkStages hc
    simp only [endpointTest,Bool.and_eq_true,beq_iff_eq,Nat.zero_add] at ht
    exact ht.1.1
  have hi' : i < l.stages.length := by omega
  have hl : laws.length = 193 := rfl
  have hL : i < laws.length := by omega
  have hLaw : laws[i]? = some laws[i]! := by rw [List.getElem?_eq_getElem hL,getElem!_pos laws i hL]
  have hrow := (checkStages_at hc hLaw (show l.stages[i]? = some (archivedStage l i) by
    simp only [archivedStage,List.getElem?_eq_getElem hi',Option.getD_some])).2
  simp only [stageTest,Nat.zero_add,ite_eq_right hi₀.ne',Bool.and_eq_true,decide_eq_true_eq] at hrow
  exact hrow.1.1

theorem endpointOpp_lt_of_stages {z : Zone} {l : Layer} {caps : Array (ℕ × ℕ)}
    (hc : checkStages opponents caps z l 0 default 0 0 laws l.stages = true)
    {i : ℕ} (hi : i ≤ 192) (hi₀ : 0 < i) :
    (archivedStage l i).shortOpp < 4 ∧ (archivedStage l i).longOpp < 4 := archiveOpponents_lt hc hi hi₀

end Favard.BalancedSchedule
