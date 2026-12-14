import Favard.BalancedFlatPackets
import Mathlib.Algebra.Order.Ring.Int
import Lean.Elab.Tactic.Omega

namespace Favard.BalancedRows.RunChecks

inductive RunProfile where
  | leaf (value : Nat)
  | branch (cut : Int) (left right : RunProfile)
  deriving Repr

def RunProfile.at : RunProfile → Int → Nat
  | .leaf v, _ => v
  | .branch c l r, x => if x < c then l.at x else r.at x

def RunProfile.lo : RunProfile → Int → Int → Nat
  | .leaf v, _, _ => v
  | .branch c l r, a, b =>
    if b < c then l.lo a b else if c ≤ a then r.lo a b else min (l.lo a b) (r.lo a b)

def RunProfile.hi : RunProfile → Int → Int → Nat
  | .leaf v, _, _ => v
  | .branch c l r, a, b =>
    if b < c then l.hi a b else if c ≤ a then r.hi a b else max (l.hi a b) (r.hi a b)

theorem lo_le (p : RunProfile) {a b x : Int} (ha : a ≤ x) (hb : x ≤ b) : p.lo a b ≤ p.at x := by
  induction p with
  | leaf v => simp [RunProfile.lo, RunProfile.at]
  | branch c l r il ir =>
    simp only [RunProfile.lo, RunProfile.at]
    split <;> rename_i h
    · rw [ite_eq_left (by omega)]; exact il
    · split <;> rename_i h'
      · rw [ite_eq_right (by omega)]; exact ir
      · split <;> rename_i hx
        · exact (min_le_left _ _).trans il
        · exact (min_le_right _ _).trans ir

theorem le_hi (p : RunProfile) {a b x : Int} (ha : a ≤ x) (hb : x ≤ b) : p.at x ≤ p.hi a b := by
  induction p with
  | leaf v => simp [RunProfile.hi, RunProfile.at]
  | branch c l r il ir =>
    by_cases h : b < c
    · have hx : x < c := by omega
      simpa [RunProfile.hi, RunProfile.at, h, hx] using il
    · by_cases h' : c ≤ a
      · have hx : ¬ x < c := by omega
        simpa [RunProfile.hi, RunProfile.at, h, h', hx] using ir
      · by_cases hx : x < c
        · simpa [RunProfile.hi, RunProfile.at, h, h', hx] using il.trans (le_max_left _ _)
        · simpa [RunProfile.hi, RunProfile.at, h, h', hx] using ir.trans (le_max_right _ _)

def segmentLeft (r : Row) (start : Nat) (d : Digit) : Int := 4*(start:Int)+boxLeft r d
def segmentRight (r : Row) (start len : Nat) (d : Digit) : Int := 4*((start+len-1:Nat):Int)+boxRight r d+3

def lowerBox (r : Row) (p : RunProfile) (start len : Nat) : Nat :=
  (digitList.map fun d => digitWeight d * p.lo (segmentLeft r start d) (segmentRight r start len d)).sum

def upperBox (r : Row) (p : RunProfile) (start len : Nat) : Nat :=
  (digitList.map fun d => digitWeight d * p.hi (segmentLeft r start d) (segmentRight r start len d)).sum

def lowerSegmentOK (r : Row) (p q : RunProfile) (start len : Nat) : Bool :=
  decide (8*start < 7*r.R → 0 < p.lo start ((start+len-1:Nat):Int)) &&
  decide (10*(1000000-r.ppm)*p.hi start ((start+len-1:Nat):Int) ≤ 1000000*lowerBox r q start len)

def upperSegmentOK (r : Row) (p q : RunProfile) (start len : Nat) : Bool :=
  decide (0 < p.lo start ((start+len-1:Nat):Int)) &&
  decide (1000000*upperBox r q start len ≤ 10*(1000000+r.ppm)*p.lo start ((start+len-1:Nat):Int))

theorem lowerAt_bound (r : Row) (p q : RunProfile) (start len j : Nat) (hj : j < len)
    (he : ∀ k, edge r.R (fun i => p.at i) k = q.at k) (d : Digit) :
    q.lo (segmentLeft r start d) (segmentRight r start len d) ≤ lowerAt r (fun i => p.at i) (start+j) d := by
  unfold lowerAt
  have hw : 0 ≤ boxRight r d + 3 - boxLeft r d := by
    simp only [boxRight, boxLeft]
    have : min ((digitValue d.2-digitValue d.1)*r.a) ((digitValue d.2-digitValue d.1)*r.b) ≤ max ((digitValue d.2-digitValue d.1)*r.a) ((digitValue d.2-digitValue d.1)*r.b) := min_le_max
    omega
  generalize hn : (boxRight r d + 3 - boxLeft r d).toNat = n
  have hb : (n:Int) = boxRight r d + 3 - boxLeft r d := by rw [← hn, Int.toNat_of_nonneg hw]
  have hs : (start+j:Nat) ≤ start+len-1 := by omega
  have hbound : (n:Int) ≤ boxRight r d + 3 - boxLeft r d := hb.le
  clear hb hn
  induction n with
  | zero =>
    simp only [minAt, he]
    apply lo_le <;> simp only [segmentLeft, segmentRight, Nat.cast_add] <;> omega
  | succ n ih =>
    simp only [minAt]
    apply le_min
    · apply ih
      omega
    · rw [he]
      apply lo_le <;> simp only [segmentLeft, segmentRight, Nat.cast_add, Nat.cast_succ] <;> omega

theorem upperAt_bound (r : Row) (p q : RunProfile) (start len j : Nat) (hj : j < len)
    (he : ∀ k, edge r.R (fun i => p.at i) k = q.at k) (d : Digit) :
    upperAt r (fun i => p.at i) (start+j) d ≤ q.hi (segmentLeft r start d) (segmentRight r start len d) := by
  unfold upperAt
  have hw : 0 ≤ boxRight r d + 3 - boxLeft r d := by
    simp only [boxRight, boxLeft]
    have : min ((digitValue d.2-digitValue d.1)*r.a) ((digitValue d.2-digitValue d.1)*r.b) ≤ max ((digitValue d.2-digitValue d.1)*r.a) ((digitValue d.2-digitValue d.1)*r.b) := min_le_max
    omega
  generalize hn : (boxRight r d + 3 - boxLeft r d).toNat = n
  have hb : (n:Int) = boxRight r d + 3 - boxLeft r d := by rw [← hn, Int.toNat_of_nonneg hw]
  have hs : (start+j:Nat) ≤ start+len-1 := by omega
  have hbound : (n:Int) ≤ boxRight r d + 3 - boxLeft r d := hb.le
  clear hb hn
  induction n with
  | zero =>
    simp only [maxAt, he]
    apply le_hi <;> simp only [segmentLeft, segmentRight, Nat.cast_add] <;> omega
  | succ n ih =>
    simp only [maxAt]
    apply max_le
    · apply ih
      omega
    · rw [he]
      apply le_hi <;> simp only [segmentLeft, segmentRight, Nat.cast_add, Nat.cast_succ] <;> omega

theorem sum_map_le {α : Type} (ds : List α) (f g : α → Nat) (h : ∀ d ∈ ds, f d ≤ g d) :
    (ds.map f).sum ≤ (ds.map g).sum := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h d (by simp)) (ih (fun x hx => h x (by simp [hx])))

theorem lowerBox_le (r : Row) (p q : RunProfile) (start len j : Nat) (hj : j < len)
    (he : ∀ k, edge r.R (fun i => p.at i) k = q.at k) :
    lowerBox r q start len ≤ lowerNum r (fun i => p.at i) (start+j) := by
  unfold lowerBox lowerNum
  apply sum_map_le
  intro d hd
  exact Nat.mul_le_mul_left _ (lowerAt_bound r p q start len j hj he d)

theorem upperNum_le (r : Row) (p q : RunProfile) (start len j : Nat) (hj : j < len)
    (he : ∀ k, edge r.R (fun i => p.at i) k = q.at k) :
    upperNum r (fun i => p.at i) (start+j) ≤ upperBox r q start len := by
  unfold upperBox upperNum
  apply sum_map_le
  intro d hd
  exact Nat.mul_le_mul_left _ (upperAt_bound r p q start len j hj he d)

theorem lowerSegment_sound (r : Row) (p q : RunProfile) (start len : Nat)
    (he : ∀ k, edge r.R (fun i => p.at i) k = q.at k)
    (h : lowerSegmentOK r p q start len = true) :
    CheckedRange (lowerCellOK r (fun i => p.at i)) start len := by
  simp only [lowerSegmentOK, Bool.and_eq_true, decide_eq_true_eq] at h
  intro j hj
  have hjlo : (start:Int) ≤ (start+j:Nat) := by omega
  have hjhi : ((start+j:Nat):Int) ≤ (start+len-1:Nat) := by omega
  have hlo := lo_le p hjlo hjhi
  have hhi := le_hi p hjlo hjhi
  simp only [lowerCellOK, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro hp
    have : 8*start < 7*r.R := by omega
    exact lt_of_lt_of_le (h.1 this) hlo
  · exact (Nat.mul_le_mul_left _ hhi).trans (h.2.trans (Nat.mul_le_mul_left _ (lowerBox_le r p q start len j hj he)))

theorem upperSegment_sound (r : Row) (p q : RunProfile) (start len : Nat)
    (he : ∀ k, edge r.R (fun i => p.at i) k = q.at k)
    (h : upperSegmentOK r p q start len = true) :
    CheckedRange (upperCellOK r (fun i => p.at i)) start len := by
  simp only [upperSegmentOK, Bool.and_eq_true, decide_eq_true_eq] at h
  intro j hj
  have hjlo : (start:Int) ≤ (start+j:Nat) := by omega
  have hjhi : ((start+j:Nat):Int) ≤ (start+len-1:Nat) := by omega
  have hlo := lo_le p hjlo hjhi
  simp only [upperCellOK, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · exact lt_of_lt_of_le h.1 hlo
  · exact (Nat.mul_le_mul_left _ (upperNum_le r p q start len j hj he)).trans (h.2.trans (Nat.mul_le_mul_left _ hlo))

def RunProfile.mirror : RunProfile → RunProfile
  | .leaf v => .leaf v
  | .branch c l r => .branch (-c) r.mirror l.mirror

theorem mirror_at (p : RunProfile) (k : Int) : p.mirror.at k = p.at (-1-k) := by
  induction p with
  | leaf v => rfl
  | branch c l r il ir =>
    simp only [RunProfile.mirror, RunProfile.at]
    by_cases hk : k < -c
    · have hk' : ¬ -1-k < c := by omega
      simp [hk, hk', ir]
    · have hk' : -1-k < c := by omega
      simp [hk, hk', il]

def edgeProfile (R : Nat) (p : RunProfile) : RunProfile :=
  .branch (-(R:Int)) (.leaf 0) (.branch 0 p.mirror (.branch R p (.leaf 0)))

theorem edgeProfile_at (R : Nat) (p : RunProfile) (k : Int) :
    edge R (fun j => p.at j) k = (edgeProfile R p).at k := by
  by_cases hk : 0 ≤ k
  · by_cases hR : k < R
    · have hi : k.toNat < R := by omega
      simp [edge, edgeIndex, cell, hk, hi, edgeProfile, RunProfile.at, show ¬ k < -(R:Int) by omega, show ¬ k < 0 by omega, hR, Int.toNat_of_nonneg hk]
    · have hi : ¬ k.toNat < R := by omega
      simp [edge, edgeIndex, cell, hk, hi, edgeProfile, RunProfile.at, show ¬ k < -(R:Int) by omega, show ¬ k < 0 by omega, hR]
  · by_cases hR : -(R:Int) ≤ k
    · have hi : (-1-k).toNat < R := by omega
      have hn : 0 ≤ -1-k := by omega
      simp [edge, edgeIndex, cell, hk, hi, edgeProfile, RunProfile.at, show ¬ k < -(R:Int) by omega, show k < 0 by omega, mirror_at, Int.toNat_of_nonneg hn]
    · have hi : ¬ (-1-k).toNat < R := by omega
      simp [edge, edgeIndex, cell, hk, hi, edgeProfile, RunProfile.at, show k < -(R:Int) by omega]

theorem lowerSegment_checked (r : Row) (p : RunProfile) (start len : Nat)
    (h : lowerSegmentOK r p (edgeProfile r.R p) start len = true) :
    CheckedRange (lowerCellOK r (fun i => p.at i)) start len :=
  lowerSegment_sound r p (edgeProfile r.R p) start len (edgeProfile_at r.R p) h

theorem upperSegment_checked (r : Row) (p : RunProfile) (start len : Nat)
    (h : upperSegmentOK r p (edgeProfile r.R p) start len = true) :
    CheckedRange (upperCellOK r (fun i => p.at i)) start len :=
  upperSegment_sound r p (edgeProfile r.R p) start len (edgeProfile_at r.R p) h

theorem lowerChecked_of_segments (r : Row) (p : RunProfile)
    (hz : p.at (r.R-1:Nat) = 0)
    (h : CheckedRange (lowerCellOK r (fun i => p.at i)) 0 r.R) :
    LowerChecked r (fun i => p.at i) := lowerChecked_of_range hz h

#print axioms lowerSegment_checked
#print axioms upperSegment_checked
#print axioms lowerChecked_of_segments

end Favard.BalancedRows.RunChecks
