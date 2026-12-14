import Favard.DualRowsAffineVertices

/-! The refined ratio check reuses the affine quarter-grid vertex packet. -/
namespace Favard.DualPower17

open DualRows

def affineVertexRatioPacketCompute (r : Template) (nodes n : ℕ) (e : ℤ) : Bool :=
  affineVertexVec r nodes (n+1) e && edgeBoundVec r nodes n e

end Favard.DualPower17
