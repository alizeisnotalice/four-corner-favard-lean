import Favard.BalancedHistoryCheck

/-! The cap array used by the layer checker, exposed for the analytic inputs. -/
namespace Favard.BalancedSchedule

def computeLayerCaps (op : Array Law) (logs : Array (Array Nat)) (z : Zone) (l : Layer) :
    Option (Array (Nat × Nat)) := do
  guard (op.size == 4 && logs.size == 4 && l.policies.size == 4)
  let mut caps := #[]
  for h in [0:4] do
    let (sc,lc) ← l.policies[h]?
    let s ← lineCap op logs z l.left h sc false
    let y ← lineCap op logs z l.left h lc true
    caps := caps.push (s,y)
  return caps

theorem checkLayer_eq_caps (laws : List Law) (op : Array Law) (logs : Array (Array Nat))
    (z : Zone) (l : Layer) : checkLayer laws op logs z l =
    ((computeLayerCaps op logs z l).map fun caps =>
      checkStages op caps z l 0 default 0 0 laws l.stages).getD false := by
  unfold checkLayer computeLayerCaps
  simp only [Option.map_eq_bind,Function.comp_apply,bind,Option.bind_assoc,Option.pure_def,Option.bind_some]

theorem checkedLayer_caps {laws : List Law} {op : Array Law} {logs : Array (Array Nat)}
    {z : Zone} {l : Layer} (h : checkLayer laws op logs z l = true) :
    ∃ caps, computeLayerCaps op logs z l = some caps ∧
      checkStages op caps z l 0 default 0 0 laws l.stages = true := by
  rw [checkLayer_eq_caps] at h
  cases hc : computeLayerCaps op logs z l with
  | none => simp [hc] at h
  | some caps => exact ⟨caps,rfl,by simpa [hc] using h⟩

def capPair (op : Array Law) (logs : Array (Array Nat)) (z : Zone) (l : Layer) (h : Nat) :
    Option (Nat × Nat) := do
  let (sc,lc) ← l.policies[h]?
  let s ← lineCap op logs z l.left h sc false
  let y ← lineCap op logs z l.left h lc true
  pure (s,y)

end Favard.BalancedSchedule
