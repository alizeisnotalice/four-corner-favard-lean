import Favard.DualPower17Packet
import Favard.DualRowsPacked

/-! Arithmetic-only imports for generated ratio and coefficient shards. -/
namespace Favard.DualPower17

open DualRows PackedLanes

def scalarCoefficientTestLite (n q w c : ℕ) : Bool :=
  (List.range n).all fun i =>
    let ratio := lane packetWidth q i
    decide (ratio^3*(7*unit+ratio) * lane packetWidth w i ≤ (8*unit^3) * lane packetWidth c i)

def scalarCoefficientPacketOKLite (r : Template) (low high n : ℕ) (e : ℤ) : Bool :=
  scalarCoefficientTestLite n (signedRatioPacket packetWidth n r e)
    (edgeWeightPacket packetWidth n r e) (coefficientPacket low high n e)

def vertexRatioPacketOKLite (r : Template) (nodes n : ℕ) (e : ℤ) : Bool :=
  vertexVec r nodes (n+1) e && edgeBoundVec r nodes n e

end Favard.DualPower17
