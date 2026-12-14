import Favard.BalancedFlatPacketReader
import Favard.BalancedFlatPackedEnvelope

/-! Fast packed reads preserve the exact scalar-window conditions. -/
namespace Favard.BalancedRows.FlatLanes

theorem packetBand_eq (upper : Bool) (R : Nat) (w : Nat → Nat) (start : Int) (n d : Nat) :
    packetBand upper R w start n d =
      (if upper then packMaxAt else packMinAt) n (edge R (packetOrdinate w))
        (fun j => start+4*(j:Int)) d := by
  induction d with
  | zero =>
    cases upper <;> simp [packetBand, packedEdge_eq, packMinAt, packMaxAt]
  | succ d ih =>
    rw [packetBand, ih, packedEdge_eq]
    have h : (fun j : Nat => edge R (packetOrdinate w) (start+(d+1:Nat)+4*(j:Int))) =
        (fun j : Nat => edge R (packetOrdinate w) (start+4*(j:Int)+(d+1:Nat))) := by
      funext j
      congr 1
      ac_rfl
    simp only [h]
    cases upper <;> rfl

private theorem minAt_append (v : Int → Nat) (i : Int) (a b : Nat) :
    min (minAt v i a) (minAt v (i+(a+1:Nat)) b) = minAt v i (a+b+1) := by
  induction b with
  | zero => simp only [minAt]
  | succ b ih =>
    rw [minAt, ← min_assoc, ih]
    change min (minAt v i (a+b+1)) (v (i+(a+1:Nat)+(b+1:Nat))) =
      min (minAt v i (a+b+1)) (v (i+(a+(b+1)+1:Nat)))
    congr 2
    omega

private theorem maxAt_append (v : Int → Nat) (i : Int) (a b : Nat) :
    max (maxAt v i a) (maxAt v (i+(a+1:Nat)) b) = maxAt v i (a+b+1) := by
  induction b with
  | zero => simp only [maxAt]
  | succ b ih =>
    rw [maxAt, ← max_assoc, ih]
    change max (maxAt v i (a+b+1)) (v (i+(a+1:Nat)+(b+1:Nat))) =
      max (maxAt v i (a+b+1)) (v (i+(a+(b+1)+1:Nat)))
    congr 2
    omega

private theorem packetBand_append (upper : Bool) (R : Nat) (w : Nat → Nat) (start : Int)
    (n a b : Nat) :
    (if upper then packedMax else packedMin) n (packetBand upper R w start n a)
      (packetBand upper R w (start+(a+1:Nat)) n b) =
        packetBand upper R w start n (a+b+1) := by
  let v := edge R (packetOrdinate w)
  have hv : ∀ k, v k < guard := fun k =>
    (edge_lt_of_ordinate_lt R (by decide) (packetOrdinate_lt w) k).trans (by decide)
  dsimp only [v] at hv
  cases upper with
  | false =>
    simp only [packetBand_eq, Bool.false_eq_true, ↓reduceIte, packMinAt_eq _ _ _ _ hv]
    rw [packedMin_eq n _ _ (fun _ _ => minAt_lt hv _ _) (fun _ _ => minAt_lt hv _ _)]
    apply pack_congr
    intro j _
    rw [show start+↑(a+1:Nat)+4*(j:Int) = start+4*(j:Int)+↑(a+1:Nat) by omega, minAt_append]
  | true =>
    simp only [packetBand_eq, ↓reduceIte, packMaxAt_eq _ _ _ _ hv]
    rw [packedMax_eq n _ _ (fun j _ => maxAt_lt hv _ _) (fun j _ => maxAt_lt hv _ _)]
    apply pack_congr
    intro j _
    rw [show start+↑(a+1:Nat)+4*(j:Int) = start+4*(j:Int)+↑(a+1:Nat) by omega, maxAt_append]

theorem balancedPacketBand_eq (upper : Bool) (R : Nat) (w : Nat → Nat) (start : Int)
    (n d : Nat) :
    balancedPacketBand upper R w start n d = packetBand upper R w start n d := by
  let merge := (if upper then packedMax else packedMin) n
  change (match d with
    | 3 => merge (packetBand upper R w start n 1) (packetBand upper R w (start+2) n 1)
    | 4 => merge (packetBand upper R w start n 1) (packetBand upper R w (start+2) n 2)
    | 5 => merge (packetBand upper R w start n 2) (packetBand upper R w (start+3) n 2)
    | _ => packetBand upper R w start n d) = _
  split
  · exact packetBand_append upper R w start n 1 1
  · exact packetBand_append upper R w start n 1 2
  · exact packetBand_append upper R w start n 2 2
  · rfl

theorem fastPackedCompare_eq (r : Row) (w : Nat → Nat) (start n : Nat) (upper : Bool) :
    fastPackedCompare r w start n upper =
      (if upper then packedUpperCompare else packedLowerCompare) r (packetOrdinate w) start n := by
  unfold fastPackedCompare
  rw [readForward_eq]
  simp only [Nat.one_mul, packetNum]
  have h (d : Digit) (j : Nat) :
      (4*(start:Int)+boxLeft r d)+4*(j:Int) = 4*((start+j:Nat):Int)+boxLeft r d := by
    omega
  cases upper with
  | false =>
    change compare n (10*(1000000-r.ppm)*pack n (fun j => packetOrdinate w (start+j)))
      (1000000*(digitList.map (fun d => digitWeight d * balancedPacketBand false r.R w
        (4*(start:Int)+boxLeft r d) n (boxRight r d+3-boxLeft r d).toNat)).sum) =
      packedLowerCompare r (packetOrdinate w) start n
    unfold packedLowerCompare packedLowerNum
    apply congrArg (fun z : List Nat =>
      compare n (10*(1000000-r.ppm)*pack n (fun j => packetOrdinate w (start+j))) (1000000*z.sum))
    apply List.map_congr_left
    intro d _
    rw [balancedPacketBand_eq, packetBand_eq]
    simp only [Bool.false_eq_true, ↓reduceIte, h]
  | true =>
    change compare n (1000000*(digitList.map (fun d => digitWeight d * balancedPacketBand true r.R w
        (4*(start:Int)+boxLeft r d) n (boxRight r d+3-boxLeft r d).toNat)).sum)
      (10*(1000000+r.ppm)*pack n (fun j => packetOrdinate w (start+j))) =
      packedUpperCompare r (packetOrdinate w) start n
    unfold packedUpperCompare packedUpperNum
    apply congrArg (fun z : List Nat => compare n (1000000*z.sum)
      (10*(1000000+r.ppm)*pack n (fun j => packetOrdinate w (start+j))))
    apply List.map_congr_left
    intro d _
    rw [balancedPacketBand_eq, packetBand_eq]
    simp only [↓reduceIte, h]

theorem packedOnes_eq (n : Nat) : laneMask n / (base-1) = pack n (fun _ => 1) := by
  have he : laneMask n = (base-1) * pack n (fun _ => 1) := by
    rw [laneMask_eq_pack, ← pack_smul]
    simp only [Nat.mul_one]
  rw [he, Nat.mul_div_cancel_left _ (by decide : 0 < base-1)]

theorem pack_initial_ones (n k : Nat) :
    pack n (fun j => if j < k then 1 else 0) = pack (min n k) (fun _ => 1) := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    cases k with
    | zero =>
      simp only [Nat.not_lt_zero, ite_false, Nat.min_zero, pack]
      have h : pack n (fun _ => 0) = 0 := by
        clear ih
        induction n with
        | zero => rfl
        | succ n ih => simp only [pack, ih, Nat.mul_zero, Nat.add_zero]
      rw [h, Nat.mul_zero, Nat.add_zero]
    | succ k =>
      rw [Nat.succ_min_succ, pack, pack]
      simp only [Nat.zero_lt_succ, ite_true, Nat.add_lt_add_iff_right, ih]

theorem fastPackedPositive_eq (r : Row) (w : Nat → Nat) (start n : Nat) (upper : Bool) :
    fastPackedPositive r w start n upper = packedPositive r (packetOrdinate w) upper start n := by
  unfold fastPackedPositive packedPositive
  dsimp only
  rw [packedOnes_eq, readForward_eq]
  simp only [Nat.one_mul]
  cases upper with
  | true => rfl
  | false =>
    simp only [Bool.false_eq_true, ite_false, Bool.false_or, decide_eq_true_eq]
    apply congrArg (fun v => compare n v (pack n (fun j => packetOrdinate w (start+j))))
    rw [← pack_initial_ones]
    apply pack_congr
    intro j _
    have h : j < (7*r.R+7)/8-start ↔ 8*(start+j) < 7*r.R := by omega
    simp only [h]

theorem fastLower_checkedRange (r : Row) (w : Nat → Nat) (start n : Nat)
    (hc : fastPackedCompare r w start n false = true)
    (hp : fastPackedPositive r w start n false = true) :
    CheckedRange (lowerCellOK r (packetOrdinate w)) start n := by
  rw [fastPackedCompare_eq] at hc
  rw [fastPackedPositive_eq] at hp
  exact packedLower_checkedRange r _ start n (packetOrdinate_lt w) hc hp

theorem fastUpper_checkedRange (r : Row) (w : Nat → Nat) (start n : Nat)
    (hpp : r.ppm ≤ 1000000) (hc : fastPackedCompare r w start n true = true)
    (hp : fastPackedPositive r w start n true = true) :
    CheckedRange (upperCellOK r (packetOrdinate w)) start n := by
  rw [fastPackedCompare_eq] at hc
  rw [fastPackedPositive_eq] at hp
  exact packedUpper_checkedRange r _ start n hpp (packetOrdinate_lt w) hc hp

#print axioms fastPackedPositive_eq
#print axioms fastLower_checkedRange
#print axioms fastUpper_checkedRange
#print axioms fastPackedCompare_eq

end Favard.BalancedRows.FlatLanes
