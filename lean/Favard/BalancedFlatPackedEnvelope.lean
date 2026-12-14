import Favard.BalancedFlatPackets
import Favard.BalancedFlatLanes

/-! Packed arithmetic for lower flat-law envelopes on arbitrary windows. -/
namespace Favard.BalancedRows.FlatLanes

theorem minAt_lt {v : Int → Nat} (h : ∀ k, v k < guard) (i : Int) (d : Nat) :
    minAt v i d < guard := by
  induction d with
  | zero => exact h i
  | succ d ih => exact (min_le_left _ _).trans_lt ih

theorem packMinAt_eq (n : Nat) (v : Int → Nat) (f : Nat → Int) (d : Nat)
    (h : ∀ k, v k < guard) :
    packMinAt n v f d = pack n (fun j => minAt v (f j) d) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [packMinAt, ih, packedMin_eq n _ _ (fun _ _ => minAt_lt h _ _)
      (fun _ _ => h _)]
    rfl

theorem pack_list_sum {α : Type} (n : Nat) (ds : List α) (f : α → Nat → Nat) :
    (ds.map (fun a => pack n (f a))).sum = pack n (fun j => (ds.map (fun a => f a j)).sum) := by
  induction ds with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    induction n with
    | zero => rfl
    | succ n ih =>
      change 0 = 0 + base*pack n (fun _ => 0)
      rw [← ih, Nat.mul_zero, Nat.add_zero]
  | cons d ds ih =>
    simp only [List.map_cons, List.sum_cons, ih, pack_add]

theorem packedLowerNum_eq (r : Row) (v : Nat → Nat) (start n : Nat)
    (h : ∀ k, edge r.R v k < guard) :
    packedLowerNum r v start n = pack n (fun j => lowerNum r v (start+j)) := by
  unfold packedLowerNum
  have he : (digitList.map (fun d => digitWeight d * packMinAt n (edge r.R v)
    (fun j => 4*((start+j:Nat):Int)+boxLeft r d) (boxRight r d + 3 - boxLeft r d).toNat)) =
    digitList.map (fun d => pack n (fun j => digitWeight d * lowerAt r v (start+j) d)) := by
    apply List.map_congr_left
    intro d _
    rw [packMinAt_eq _ _ _ _ h, pack_smul]
    rfl
  rw [he, pack_list_sum]
  rfl

theorem packedLowerCompare_sound (r : Row) (v : Nat → Nat) (start n : Nat)
    (h : ∀ k, edge r.R v k < guard)
    (ha : ∀ j < n, 10*(1000000-r.ppm)*v (start+j) < guard)
    (hb : ∀ j < n, 1000000*lowerNum r v (start+j) < guard)
    (hc : packedLowerCompare r v start n = true) :
    ∀ j < n, 10*(1000000-r.ppm)*v (start+j) ≤ 1000000*lowerNum r v (start+j) := by
  unfold packedLowerCompare at hc
  rw [packedLowerNum_eq _ _ _ _ h, ← pack_smul, ← pack_smul] at hc
  exact compare_sound n _ _ ha hb hc

theorem maxAt_lt {v : Int → Nat} (h : ∀ k, v k < guard) (i : Int) (d : Nat) :
    maxAt v i d < guard := by
  induction d with
  | zero => exact h i
  | succ d ih => exact max_lt ih (h _)

theorem packMaxAt_eq (n : Nat) (v : Int → Nat) (f : Nat → Int) (d : Nat)
    (h : ∀ k, v k < guard) :
    packMaxAt n v f d = pack n (fun j => maxAt v (f j) d) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [packMaxAt, ih, packedMax_eq n _ _ (fun _ _ => maxAt_lt h _ _)
      (fun _ _ => h _)]
    rfl

theorem packedUpperNum_eq (r : Row) (v : Nat → Nat) (start n : Nat)
    (h : ∀ k, edge r.R v k < guard) :
    packedUpperNum r v start n = pack n (fun j => upperNum r v (start+j)) := by
  unfold packedUpperNum
  have he : (digitList.map (fun d => digitWeight d * packMaxAt n (edge r.R v)
    (fun j => 4*((start+j:Nat):Int)+boxLeft r d) (boxRight r d + 3 - boxLeft r d).toNat)) =
    digitList.map (fun d => pack n (fun j => digitWeight d * upperAt r v (start+j) d)) := by
    apply List.map_congr_left
    intro d _
    rw [packMaxAt_eq _ _ _ _ h, pack_smul]
    rfl
  rw [he, pack_list_sum]
  rfl

theorem packedUpperCompare_sound (r : Row) (v : Nat → Nat) (start n : Nat)
    (h : ∀ k, edge r.R v k < guard)
    (ha : ∀ j < n, 1000000*upperNum r v (start+j) < guard)
    (hb : ∀ j < n, 10*(1000000+r.ppm)*v (start+j) < guard)
    (hc : packedUpperCompare r v start n = true) :
    ∀ j < n, 1000000*upperNum r v (start+j) ≤ 10*(1000000+r.ppm)*v (start+j) := by
  unfold packedUpperCompare at hc
  rw [packedUpperNum_eq _ _ _ _ h, ← pack_smul, ← pack_smul] at hc
  exact compare_sound n _ _ ha hb hc

theorem edge_lt_of_ordinate_lt (R : Nat) {v : Nat → Nat} {B : Nat}
    (hB : 0 < B) (h : ∀ j, v j < B) (k : Int) : edge R v k < B := by
  unfold edge cell
  split
  · exact h _
  · exact hB

theorem minAt_bounded {v : Int → Nat} {B : Nat} (h : ∀ k, v k ≤ B) (i : Int) (d : Nat) :
    minAt v i d ≤ B := by
  induction d with
  | zero => exact h i
  | succ d ih => exact (min_le_left _ _).trans ih

theorem maxAt_bounded {v : Int → Nat} {B : Nat} (h : ∀ k, v k ≤ B) (i : Int) (d : Nat) :
    maxAt v i d ≤ B := by
  induction d with
  | zero => exact h i
  | succ d ih => exact max_le ih (h _)

theorem digit_sum_bound {f : Digit → Nat} {B : Nat} (h : ∀ d, f d ≤ B) :
    (digitList.map (fun d => digitWeight d*f d)).sum ≤ 40*B := by
  have H (ds : List Digit) :
      (ds.map (fun d => digitWeight d*f d)).sum ≤ (ds.map digitWeight).sum*B := by
    induction ds with
    | nil => simp
    | cons d ds ih =>
      simp only [List.map_cons, List.sum_cons, Nat.add_mul]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ (h _)) ih
  exact H digitList

theorem packedPositive_sound (r : Row) (v : Nat → Nat) (upper : Bool) (start n : Nat)
    (hv : ∀ j, v j < 2^40) (hc : packedPositive r v upper start n = true) :
    ∀ j < n, (upper = true ∨ 8*(start+j) < 7*r.R) → 0 < v (start+j) := by
  let t := fun j => if upper || decide (8*(start+j) < 7*r.R) then 1 else 0
  have hguard (j : Nat) (hj : j < n) : t j < guard := by
    dsimp [t]
    split <;> decide
  have h' := compare_sound n t _ hguard
    (fun j _ => (hv (start+j)).trans (by decide)) hc
  intro j hj hp
  have he : t j = 1 := by
    rcases hp with h|h <;> simp [t,h]
  exact Nat.lt_of_succ_le (by simpa only [he] using h' j hj)

theorem packedLower_checkedRange (r : Row) (v : Nat → Nat) (start n : Nat)
    (hv : ∀ j, v j < 2^40) (hc : packedLowerCompare r v start n = true)
    (hp : packedPositive r v false start n = true) :
    CheckedRange (lowerCellOK r v) start n := by
  have hB := edge_lt_of_ordinate_lt r.R (by decide : 0 < 2^40) hv
  have hEdge : ∀ k, edge r.R v k < guard := fun k => (hB k).trans (by decide)
  have hBound (j : Nat) : lowerNum r v j ≤ 40*2^40 :=
    digit_sum_bound (fun d => minAt_bounded (fun k => (hB k).le) _ _)
  have hCheck := packedLowerCompare_sound r v start n hEdge (fun j _ => by
    have hlim : 10*(1000000-r.ppm) ≤ 10*1000000 := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    exact (Nat.mul_le_mul hlim (hv (start+j)).le).trans_lt (by decide)) (fun j _ =>
      (Nat.mul_le_mul_left _ (hBound (start+j))).trans_lt (by decide)) hc
  intro j hj
  simp only [lowerCellOK, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨fun h => packedPositive_sound r v false start n hv hp j hj (Or.inr h), hCheck j hj⟩

theorem packedUpper_checkedRange (r : Row) (v : Nat → Nat) (start n : Nat)
    (hpp : r.ppm ≤ 1000000) (hv : ∀ j, v j < 2^40) (hc : packedUpperCompare r v start n = true)
    (hp : packedPositive r v true start n = true) :
    CheckedRange (upperCellOK r v) start n := by
  have hB := edge_lt_of_ordinate_lt r.R (by decide : 0 < 2^40) hv
  have hEdge : ∀ k, edge r.R v k < guard := fun k => (hB k).trans (by decide)
  have hBound (j : Nat) : upperNum r v j ≤ 40*2^40 :=
    digit_sum_bound (fun d => maxAt_bounded (fun k => (hB k).le) _ _)
  have hCheck := packedUpperCompare_sound r v start n hEdge (fun j _ =>
      (Nat.mul_le_mul_left _ (hBound (start+j))).trans_lt (by decide)) (fun j _ => by
    have hlim : 10*(1000000+r.ppm) ≤ 10*2000000 :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_left hpp _)
    exact (Nat.mul_le_mul hlim (hv (start+j)).le).trans_lt (by decide)) hc
  intro j hj
  simp only [upperCellOK, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨packedPositive_sound r v true start n hv hp j hj (Or.inl rfl), hCheck j hj⟩

#print axioms packedLowerCompare_sound
#print axioms packedUpperCompare_sound

end Favard.BalancedRows.FlatLanes
