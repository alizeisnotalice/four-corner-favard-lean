import Favard.DualPower17AffineScalarCompute
import Favard.DualPower17ScalarPacket

/-! Lift exact affine packet checks into the existing refined inverse-moment certificate. -/
namespace Favard.DualPower17

open DualRows

theorem affineVertexRatioPacket_eq (r : Template) (nodes n : ℕ) (e : ℤ) :
    affineVertexRatioPacketCompute r nodes n e = vertexRatioPacketOK r nodes n e := by
  simp only [affineVertexRatioPacketCompute, vertexRatioPacketOK, affineVertexVec_eq]

theorem affineRatioPackets_to_scalar {r : Template} {nodes length : ℕ}
    (h : PacketProofs (fun k => affineVertexRatioPacketCompute r nodes 128 (128*k) = true) length) :
    PacketProofs (fun k => vertexRatioPacketOK r nodes 128 (128*k) = true) length := by
  simpa only [affineVertexRatioPacket_eq] using h

#print axioms affineRatioPackets_to_scalar

end Favard.DualPower17
