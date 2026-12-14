import Favard.DualRowsBands
import Favard.PackedDualWeights

/-! Packed executable checks for the degree-four tangent coefficient. -/
namespace Favard.DualPower17

open DualRows PackedLanes

def packetWidth : ℕ := 160

/-- Each proposed weighted coefficient uses two 32-bit limbs. -/
def coefficientPacket (low high n : ℕ) (e : ℤ) : ℕ :=
  signedLimbPacket packetWidth n low e + 2^32 * signedLimbPacket packetWidth n high e

def coefficientPacketOK (r : Template) (low high n : ℕ) (e : ℤ) : Bool :=
  let ratios := signedRatioPacket packetWidth n r e
  let weights := edgeWeightPacket packetWidth n r e
  let square := mulBits packetWidth n ratios ratios 22
  let cube := mulBits packetWidth n square ratios 22
  let tangentNumerator := mulBits packetWidth n cube (ratios + constant packetWidth n (7*unit)) 24
  let weighted := mulBits packetWidth n tangentNumerator weights 24
  leAll packetWidth n ratios (constant packetWidth n (4*unit)) &&
    leAll packetWidth n weights (constant packetWidth n 10000000) &&
    leAll packetWidth n weighted ((8*unit^3)*coefficientPacket low high n e)

def maxPacketWindows (n values : ℕ) : ℕ → ℕ
  | 0 => window packetWidth n values 0
  | k+1 => maxVec packetWidth n (window packetWidth n values (k+1)) (maxPacketWindows n values k)

def tangentCellPacketOK (r : Template) (low high bound n : ℕ) (e : ℤ) : Bool :=
  let scores := sumBands r (fun lo hi =>
    let k := (hi-lo).toNat
    maxPacketWindows n (coefficientPacket low high (n+k) (e-hi)) k)
  leAll packetWidth n scores (160*bound*forwardLimbPacket packetWidth n r.weights e.toNat)

end Favard.DualPower17
