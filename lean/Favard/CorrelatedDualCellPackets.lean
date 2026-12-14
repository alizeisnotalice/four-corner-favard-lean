import Favard.CorrelatedDualReplay
import Favard.DualRowsPacked

/-! The packed destination comparison at the witness's smaller constant.
The local elaborator accesses matching helper proofs in the pinned
`DualRowsPacked` module. Relocating this comparison to that module permits
direct use of those helpers. -/
namespace Favard.DualCorrelated

open DualRows (Template majorantVec weightVec cellWeight unit sum16 upper limb)
open PackedLanes

open Lean Elab Term in
elab "packedPrivateLemma " lemmaName:ident : term => do
  let name := (Name.num `_private.Favard.DualRowsPacked 0) ++ `Favard.DualRows ++ lemmaName.getId
  let _ ← getConstInfo name
  return mkConst name

def cellPacketOK (r : Template) (n : ℕ) (e : ℤ) : Bool :=
  leAll 160 n (100000*majorantVec r n e) (115313*16*unit^3*weightVec r n e)

theorem cellPacketOK_sound {r : Template} {n : ℕ} {e : ℤ} (hab : r.A ≤ r.B)
    (hc : cellPacketOK r n e = true) {i : ℕ} (hi : i < n) :
    cellOK r 115313 100000 (e+i) = true := by
  have hw (j : ℤ) : cellWeight r j ≤ 2^32 := by
    unfold cellWeight
    split
    · exact (Nat.mod_lt _ (by decide)).le
    · decide
  have hu (j : ℤ) : sum16 (upper r j) ≤ 16*2^128 :=
    (packedPrivateLemma upperSum_le) r j
  have hmajor := (packedPrivateLemma majorantVec_eq) r n e hab
  have hweight := (packedPrivateLemma weightVec_eq) r n e
  simp only [cellPacketOK,hmajor,hweight,(packedPrivateLemma sample_scale)] at hc
  have hh := (packedPrivateLemma sample_compare)
    (fun t => (Nat.mul_le_mul_left 100000 (hu t)).trans_lt (by decide))
    (fun t => (Nat.mul_le_mul_left (115313*16*unit^3) (hw t)).trans_lt (by decide)) hc hi
  exact decide_eq_true hh

end Favard.DualCorrelated
