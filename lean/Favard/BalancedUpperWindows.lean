import Favard.BalancedUpperVals

/-! Assemble small kernel certificates into an entire production wall. -/
namespace Favard.BalancedRows

def Window (row : UpperRow) (start count : Nat) : Prop :=
  ∀ j < count, blockOK row (start+j) = true

def windowOK (row : UpperRow) (start count : Nat) : Bool :=
  (List.range count).all fun j => blockOK row (start+j)

theorem window_of_check (row : UpperRow) (start count : Nat)
    (h : windowOK row start count = true) : Window row start count :=
  fun j hj => List.all_eq_true.mp h j (List.mem_range.mpr hj)

theorem window_join {row : UpperRow} {start n m : Nat}
    (ha : Window row start n) (hb : Window row (start+n) m) :
    Window row start (n+m) := by
  intro j hj
  by_cases h : j < n
  · exact ha j h
  · have hle := Nat.le_of_not_gt h
    have hj' : j-n < m := (Nat.sub_lt_iff_lt_add hle).mpr (by simpa [Nat.add_comm] using hj)
    have he : (start+n)+(j-n) = start+j := by
      rw [Nat.add_assoc, Nat.add_comm n (j-n), Nat.sub_add_cancel hle]
    simpa only [he] using hb (j-n) hj'

theorem wallCheck_of_window (row : UpperRow) (h : Window row 0 97) :
    wallCheck row :=
  wallCheck_of_blocks row (fun b hb => by simpa only [Nat.zero_add] using h b hb)

end Favard.BalancedRows
