import Favard.DualRowsSound
import Favard.PackedLanes
import Favard.PackedDualWindow

/-! Packed positivity for a common weight on the full real line. -/
noncomputable section
open MeasureTheory Favard.PackedLanes

namespace Favard.DualCorrelated

def weightPacket (r : DualRows.Template) (k : ℕ) : Bool :=
  let n := min 256 (r.R-256*k)
  leAll 160 n (ones 160 n) (DualRows.forwardLimbPacket 160 n r.weights (256*k))

def weightPositive (r : DualRows.Template) : Bool :=
  (List.range ((r.R+255)/256)).all (weightPacket r)

private theorem limb_pos {r : DualRows.Template} (hpos : weightPositive r = true) (i : ℕ)
    (hi : i < r.R) : 0 < DualRows.limb r.weights i := by
  let k := i/256
  let j := i%256
  let n := min 256 (r.R-256*k)
  have hk : k < (r.R+255)/256 := by dsimp [k]; omega
  have hj : j < n := by dsimp [n,k,j]; omega
  have hId : 256*k+j = i := by dsimp [k,j]; omega
  have hn : n ≤ 256 := min_le_left ..
  change (List.range ((r.R+255)/256)).all (weightPacket r) = true at hpos
  have h := List.all_eq_true.mp hpos k (List.mem_range.mpr hk)
  change leAll 160 n (ones 160 n) (DualRows.forwardLimbPacket 160 n r.weights (256*k)) = true at h
  rw [DualRows.forwardLimbPacket_eq (by decide) hn] at h
  let v := fun l => DualRows.limb r.weights (256*k+l)
  have hv (l : ℕ) : v l < 2^32 := Nat.mod_lt _ (by decide)
  have hv' (l : ℕ) (_ : l < n) : v l < 2^160 := (hv l).trans (by decide)
  have h := leAll_sound (by decide : 0 < 160) (fits_ones (by decide) n) (pack_fits hv')
    (fun l hl => by rw [lane_ones (by decide : 0 < 160) hl]; decide)
    (fun l hl => by rw [lane_pack hv' hl]; exact (hv l).trans (by decide)) h hj
  rw [lane_ones (by decide : 0 < 160) hj,lane_pack hv' hj] at h
  have h' : 1 ≤ DualRows.limb r.weights i := by simpa only [v,hId] using h
  exact Nat.zero_lt_one.trans_le h'

theorem weightBounds {r : DualRows.Template} (hpos : weightPositive r = true) (x : ℝ) :
    1 ≤ DualRows.weight r x ∧ DualRows.weight r x ≤ 4294967296 := by
  let i := DualRows.edgeAbs ⌊(r.R:ℝ)*x⌋
  change (1:ℝ) ≤ ((if i < r.R then DualRows.limb r.weights i else 1 : ℕ):ℝ) ∧ _
  change _ ∧ ((if i < r.R then DualRows.limb r.weights i else 1 : ℕ):ℝ) ≤ _
  by_cases hi : i < r.R
  · rw [ite_eq_left hi]
    have h₀ := limb_pos hpos i hi
    have h₁ : DualRows.limb r.weights i < 4294967296 := Nat.mod_lt _ (by decide)
    exact ⟨by exact_mod_cast h₀,by exact_mod_cast h₁.le⟩
  · rw [ite_eq_right hi]
    norm_num

theorem weightAdmissible {r : DualRows.Template} (hpos : weightPositive r = true) :
    DualSpatial.Weight (DualRows.weight r) := by
  have hm : Measurable (fun k : ℤ => ((DualRows.cellWeight r k:ℕ):ℝ)) := measurable_of_countable _
  exact ⟨hm.comp (Int.measurable_floor.comp (by fun_prop)),
    fun x => zero_le_one.trans (weightBounds hpos x).1,
    4294967296, fun x => (weightBounds hpos x).2⟩

end Favard.DualCorrelated
