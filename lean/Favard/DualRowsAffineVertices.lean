import Favard.DualRowsSplitCells
import Favard.PackedDualNumerator

/-! Evaluate vertex numerators as exact affine packets when the source mesh is aligned. -/
namespace Favard.DualRows
open PackedLanes

def affineVertexVec (r : Template) (nodes n : ℕ) (e : ℤ) : Bool :=
  if 0 < r.D ∧ r.D ∣ r.R ∧ limb r.ordinates (r.R/r.D) = 0 then
    leAll 160 n (unit * numeratorAffinePacket 160 n r e)
      (mulBits 160 n (denominatorVec r n e) (vertexRatiosVec nodes n e) 32)
  else vertexVec r nodes n e

theorem affineVertexVec_eq (r : Template) (nodes n : ℕ) (e : ℤ) :
    affineVertexVec r nodes n e = vertexVec r nodes n e := by
  unfold affineVertexVec
  split
  · next h =>
      rw [numeratorAffinePacket_eq 160 n r e (by decide) h.1 h.2.1 h.2.2]
      rfl
  · rfl

theorem checked_packed_vertices_affine_split (r : Template) (nodes : ℕ)
    (hsize : 0 < r.R ∧ r.R%32 = 0) (hD : 0 < r.D ∧ r.D ≤ 2^32)
    (hrange : r.R ≤ r.A ∧ r.A < r.B ∧ 2*r.B ≤ 3*r.R)
    (hp : checkedBlocks (posTest r) (r.R/32))
    (hv : checkedPackets (fun n e => affineVertexVec r nodes n e) (4*r.R+1) ((4*r.R+256)/256))
    (he : checkedPackets (fun n e => edgeBoundVec r nodes n e) (4*r.R) ((4*r.R+255)/256))
    (hc : checkedPackets (fun n e => splitCellVec r n e) r.R ((r.R+255)/256)) : Checked r := by
  have h : (fun n e : ℕ => affineVertexVec r nodes n e) = (fun n e : ℕ => vertexVec r nodes n e) := by
    funext n e
    exact affineVertexVec_eq r nodes n e
  rw [h] at hv
  exact checked_packed_vertices_split r nodes hsize hD hrange hp hv he hc

end Favard.DualRows
