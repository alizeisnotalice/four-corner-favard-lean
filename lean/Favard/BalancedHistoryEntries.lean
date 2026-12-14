import Favard.BalancedHistoryStageSound

/-! Read each archived stage at its index, including its previous entries. -/
namespace Favard.BalancedSchedule

def previousEntry {α β : Type} (f : α → β) (init : β) (xs : List α) : Nat → β
  | 0 => init
  | k+1 => (xs[k]?.map f).getD init

private theorem previousEntry_cons {α β : Type} (f : α → β) (init : β)
    (x : α) (xs : List α) {k : Nat} (hk : k < xs.length) :
    previousEntry f init (x::xs) (k+1) = previousEntry f (f x) xs k := by
  cases k with
  | zero => rfl
  | succ k =>
    simp only [previousEntry,List.getElem?_cons_succ]
    have hq : k < xs.length := by omega
    rw [List.getElem?_eq_getElem hq]
    rfl

theorem checkStages_at
    {op : Array Law} {caps : Array (Nat × Nat)} {z : Zone} {layer : Layer}
    {i S₀ Y₀ : Nat} {prev : Law} {laws : List Law} {stages : List Stage}
    (hc : checkStages op caps z layer i prev S₀ Y₀ laws stages = true)
    {k : Nat} {law : Law} {st : Stage} (hl : laws[k]? = some law) (hs : stages[k]? = some st) :
    0 < law.d ∧
    stageTest op caps z (i+k) (previousEntry id prev laws k)
      (previousEntry (fun q : Stage => q.short*billionth) S₀ stages k)
      (previousEntry (fun q : Stage => q.long*billionth) Y₀ stages k) law st = true := by
  induction k generalizing i S₀ Y₀ prev laws stages with
  | zero =>
    cases laws with
    | nil => simp at hl
    | cons now rest =>
      cases stages with
      | nil => simp at hs
      | cons entry tail =>
        simp only [List.getElem?_cons_zero,Option.some.injEq] at hl hs
        subst now
        subst entry
        obtain ⟨hd,hstage,_⟩ := checkStages_cons_iff.mp hc
        exact ⟨Nat.pos_of_ne_zero hd,by simpa only [Nat.add_zero,previousEntry] using hstage⟩
  | succ k ih =>
    cases laws with
    | nil => simp at hl
    | cons now rest =>
      cases stages with
      | nil => simp at hs
      | cons entry tail =>
        obtain ⟨_,_,hc'⟩ := checkStages_cons_iff.mp hc
        simp only [List.getElem?_cons_succ] at hl hs
        obtain ⟨hkL,_⟩ := List.getElem?_eq_some_iff.mp hl
        obtain ⟨hkS,_⟩ := List.getElem?_eq_some_iff.mp hs
        rw [previousEntry_cons _ _ _ _ hkL,previousEntry_cons _ _ _ _ hkS,
          previousEntry_cons _ _ _ _ hkS]
        have hh := ih (i:=i+1) (S₀:=entry.short*billionth) (Y₀:=entry.long*billionth)
          (prev:=now) (laws:=rest) (stages:=tail) hc' hl hs
        simpa only [id_eq,Nat.add_right_comm,Nat.add_assoc] using hh

end Favard.BalancedSchedule
