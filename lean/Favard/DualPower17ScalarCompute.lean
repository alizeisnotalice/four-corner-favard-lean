import Favard.DualPower17Packet
import Favard.DualRowsPacked

/-! Computational portions of the refined inverse-moment vertex and coefficient checks. -/
namespace Favard.DualPower17

open DualRows PackedLanes

def vertexRatioPacketCompute (r : Template) (nodes n : ℕ) (e : ℤ) : Bool :=
  vertexVec r nodes (n+1) e && edgeBoundVec r nodes n e

def scalarCoefficientTestCompute (n q w c : ℕ) : Bool :=
  (List.range n).all fun i => decide
    ((lane packetWidth q i)^3*(7*unit+lane packetWidth q i)*lane packetWidth w i ≤
      (8*unit^3)*lane packetWidth c i)

def scalarCoefficientPacketCompute (r : Template) (low high n : ℕ) (e : ℤ) : Bool :=
  scalarCoefficientTestCompute n (signedRatioPacket packetWidth n r e)
    (edgeWeightPacket packetWidth n r e) (coefficientPacket low high n e)

end Favard.DualPower17
