import Favard.CorrelatedDual244
import Favard.PackedLanes
import Favard.PackedDualWindow

/-! Positivity, boundedness and measurability of the common witness. -/
noncomputable section
open MeasureTheory Favard.PackedLanes

namespace Favard.DualCorrelated

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000000

private def weightPacket (k : ℕ) : Bool :=
  let n := min 256 (4320-256*k)
  leAll 160 n (ones 160 n) (DualRows.forwardLimbPacket 160 n row244Weights (256*k))

private theorem weight_check : (List.range 17).all weightPacket = true := by
  decide +kernel

private theorem limb_pos (i : ℕ) (hi : i < 4320) : 0 < DualRows.limb row244Weights i := by
  let k := i/256
  let j := i%256
  let n := min 256 (4320-256*k)
  have hk : k < 17 := by omega
  have hj : j < n := by dsimp [n,k,j]; omega
  have hId : 256*k+j = i := by dsimp [k,j]; omega
  have hn : n ≤ 256 := min_le_left ..
  have h := List.all_eq_true.mp weight_check k (List.mem_range.mpr hk)
  change leAll 160 n (ones 160 n) (DualRows.forwardLimbPacket 160 n row244Weights (256*k)) = true at h
  rw [DualRows.forwardLimbPacket_eq (by decide) hn] at h
  let v := fun l => DualRows.limb row244Weights (256*k+l)
  have hv (l : ℕ) : v l < 2^32 := Nat.mod_lt _ (by decide)
  have hv' (l : ℕ) (_ : l < n) : v l < 2^160 := (hv l).trans (by decide)
  have h := leAll_sound (by decide : 0 < 160) (fits_ones (by decide) n) (pack_fits hv')
    (fun l hl => by rw [lane_ones (by decide : 0 < 160) hl]; decide)
    (fun l hl => by rw [lane_pack hv' hl]; exact (hv l).trans (by decide)) h hj
  rw [lane_ones (by decide : 0 < 160) hj,lane_pack hv' hj] at h
  have h' : 1 ≤ DualRows.limb row244Weights i := by simpa only [v,hId] using h
  exact Nat.zero_lt_one.trans_le h'

theorem row244_weight_bounds (x : ℝ) :
    1 ≤ DualRows.weight row244Panel0 x ∧ DualRows.weight row244Panel0 x ≤ 4294967296 := by
  let i := DualRows.edgeAbs ⌊(row244Panel0.R:ℝ)*x⌋
  change (1:ℝ) ≤ ((if i < 4320 then DualRows.limb row244Weights i else 1 : ℕ):ℝ) ∧ _
  change _ ∧ ((if i < 4320 then DualRows.limb row244Weights i else 1 : ℕ):ℝ) ≤ _
  by_cases hi : i < 4320
  · rw [ite_eq_left hi]
    have hpos := limb_pos i hi
    have hle : DualRows.limb row244Weights i < 4294967296 := Nat.mod_lt _ (by decide)
    exact ⟨by exact_mod_cast hpos,by exact_mod_cast hle.le⟩
  · rw [ite_eq_right hi]
    norm_num

theorem row244_weight_ok : DualSpatial.Weight (DualRows.weight row244Panel0) := by
  have hm : Measurable (fun k : ℤ => ((DualRows.cellWeight row244Panel0 k:ℕ):ℝ)) :=
    measurable_of_countable _
  exact ⟨hm.comp (Int.measurable_floor.comp (by fun_prop)),
    fun x => le_trans zero_le_one (row244_weight_bounds x).1,
    4294967296, fun x => (row244_weight_bounds x).2⟩

theorem row244_profile_comparable : DualSpatial.Comparable (coarseProfile row244Panel0 180) :=
  row244Panel0_checked.comparable

#print axioms row244_weight_bounds
#print axioms row244_weight_ok
#print axioms row244_profile_comparable

end Favard.DualCorrelated
