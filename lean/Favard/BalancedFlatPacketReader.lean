import Favard.BalancedFlatPackets
import Favard.BalancedFlatLanes
import Lean.Elab.Tactic.Omega

/-! An exact contiguous slice of the 64-ordinate input words. -/
namespace Favard.BalancedRows.FlatLanes

theorem inputBase_pos : 0 < inputBase := by decide
theorem wordBase_pos : 0 < wordBase := by decide

theorem readWords_digit (w : Nat → Nat) (first n j : Nat) (hj : j < 64*n) :
    (readWords w first n / inputBase^j) % inputBase =
      packetOrdinate w (64*first+j) := by
  induction n generalizing first j with
  | zero => omega
  | succ n ih =>
    rw [readWords]
    by_cases h : j < 64
    · have hs : 64-j = (63-j)+1 := by omega
      have hsplit : wordBase = inputBase^j * (inputBase*inputBase^(63-j)) := by
        unfold wordBase
        rw [Nat.mul_comm inputBase, ← Nat.pow_succ, ← Nat.pow_add]
        congr 1
        omega
      rw [hsplit, Nat.mul_assoc (inputBase^j), Nat.add_mul_div_left _ _
        (Nat.pow_pos inputBase_pos)]
      have hmod : (w first % (inputBase^j * (inputBase*inputBase^(63-j))) / inputBase^j) % inputBase =
          (w first / inputBase^j) % inputBase := by
        rw [Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod]
      rw [Nat.mul_assoc, Nat.add_mul_mod_self_left, hmod]
      have hdiv : (64*first+j)/64 = first := by omega
      have hrem : (64*first+j)%64 = j := by omega
      rw [packetOrdinate, hdiv, hrem, Nat.shiftRight_eq_div_pow, inputBase, Nat.pow_mul]
    · let k := j-64
      have hk : k < 64*n := by dsimp [k]; omega
      have hjk : j = 64+k := by dsimp [k]; omega
      rw [hjk, Nat.pow_add, ← Nat.div_div_eq_div_mul, ← show wordBase = inputBase^64 by rfl,
        Nat.add_mul_div_left _ _ wordBase_pos, Nat.div_eq_of_lt (Nat.mod_lt _ wordBase_pos),
        Nat.zero_add, ih (first+1) k hk]
      congr 1
      omega

theorem gather_readWords (w : Nat → Nat) (first words skip spacing n : Nat)
    (h : ∀ j < n, skip+spacing*j < 64*words) :
    gather inputBase spacing n (readWords w first words / inputBase^skip) =
      pack n (fun j => packetOrdinate w (64*first+skip+spacing*j)) := by
  rw [gather_eq]
  apply pack_congr
  intro j hj
  rw [Nat.div_div_eq_div_mul, ← Nat.pow_add, readWords_digit w first words _ (h j hj),
    Nat.add_assoc]

theorem readForward_eq (w : Nat → Nat) (start step n : Nat) :
    readForward w start step n = pack n (fun j => packetOrdinate w (start+step*j)) := by
  unfold readForward
  dsimp only
  rw [gather_readWords (h:=fun j hj => by
    have hmul := Nat.mul_le_mul_left step (show j ≤ n-1 by omega)
    have hd := Nat.lt_div_mul_add (a:=start%64+step*(n-1)) (b:=64) (by decide)
    omega)]
  apply pack_congr
  intro j _
  have h := Nat.mod_add_div start 64
  congr 1
  omega

theorem readBackward_eq (w : Nat → Nat) (first step n : Nat) (hfirst : step*(n-1) ≤ first) :
    readBackward w first step n = pack n (fun j => packetOrdinate w (first-step*j)) := by
  let last := first-step*(n-1)
  let peak := last%64+step*(n-1)
  unfold readBackward
  dsimp only
  rw [gatherReverse_eq, Nat.mul_zero, Nat.add_zero]
  change pack n (fun j => readWords w (last/64) (peak/64+1) / inputBase^(last%64) /
    inputBase^(step*(n-1-j)) % inputBase) = _
  apply pack_congr
  intro j hj
  have hstep := Nat.mul_le_mul_left step (Nat.sub_le (n-1) j)
  have hd := Nat.lt_div_mul_add (a:=peak) (b:=64) (by decide)
  rw [Nat.div_div_eq_div_mul, ← Nat.pow_add, readWords_digit w _ _ _ (by dsimp [peak] at hd; omega)]
  have h := Nat.mod_add_div last 64
  have h' : last + step*(n-1) = first := Nat.sub_add_cancel hfirst
  have hm : step*(n-1-j)+step*j = step*(n-1) := by
    rw [← Nat.mul_add, Nat.sub_add_cancel (show j ≤ n-1 by omega)]
  congr 1
  omega

theorem packedEdge_eq (R : Nat) (w : Nat → Nat) (start : Int) (n : Nat) :
    packedEdge R w start n = pack n (fun j => edge R (packetOrdinate w) (start+4*(j:Int))) := by
  let last := start+4*((n-1 : Nat):Int)
  change (if (R:Int) ≤ start ∨ last < -(R:Int) then 0
    else if 0 ≤ start ∧ last < (R:Int) then readForward w start.toNat 4 n
    else if -(R:Int) ≤ start ∧ last < 0 then readBackward w (-1-start).toNat 4 n
    else pack n (fun j => edge R (packetOrdinate w) (start+4*(j:Int)))) = _
  by_cases hz : (R:Int) ≤ start ∨ last < -(R:Int)
  · rw [ite_eq_left hz]
    have hzero : pack n (fun _ => 0) = 0 := by
      clear hz last
      induction n with
      | zero => rfl
      | succ n ih => rw [pack, ih, Nat.mul_zero, Nat.add_zero]
    rw [← hzero]
    apply pack_congr
    intro j hj
    unfold edge cell edgeIndex
    split <;> rename_i hk
    · split
      · obtain hz|hz := hz <;> (try dsimp [last] at hz) <;> omega
      · rfl
    · split
      · obtain hz|hz := hz <;> (try dsimp [last] at hz) <;> omega
      · rfl
  rw [ite_eq_right hz]
  by_cases hp : 0 ≤ start ∧ last < (R:Int)
  · rw [ite_eq_left hp, readForward_eq]
    apply pack_congr
    intro j hj
    have h₀ : 0 ≤ start+4*(j:Int) := by omega
    have hR : (start+4*(j:Int)).toNat < R := by dsimp [last] at *; omega
    rw [edge, edgeIndex, ite_eq_left h₀, cell, ite_eq_left hR]
    congr 1
    omega
  rw [ite_eq_right hp]
  by_cases hn : -(R:Int) ≤ start ∧ last < 0
  · have hN : 4*(n-1) ≤ (-1-start).toNat := by dsimp [last] at *; omega
    rw [ite_eq_left hn, readBackward_eq _ _ _ _ hN]
    apply pack_congr
    intro j hj
    have h₀ : ¬ 0 ≤ start+4*(j:Int) := by dsimp [last] at *; omega
    have hR : (-1-(start+4*(j:Int))).toNat < R := by dsimp [last] at *; omega
    rw [edge, edgeIndex, ite_eq_right h₀, cell, ite_eq_left hR]
    congr 1
    omega
  exact ite_eq_right hn

#print axioms packedEdge_eq

#print axioms gather_readWords

end Favard.BalancedRows.FlatLanes
