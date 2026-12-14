import Favard.CoarseTangent331616.Data
import Favard.DualPower17AffineScalarCompute
namespace Favard.CoarseTangent331616
open DualRows DualPower17 PackedLanes
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem ratio0 : affineVertexRatioPacketCompute row nodes 128 0 = true := by decide +kernel
theorem ratio1 : affineVertexRatioPacketCompute row nodes 128 128 = true := by decide +kernel
theorem ratio2 : affineVertexRatioPacketCompute row nodes 128 256 = true := by decide +kernel
theorem ratio3 : affineVertexRatioPacketCompute row nodes 128 384 = true := by decide +kernel
theorem ratio4 : affineVertexRatioPacketCompute row nodes 128 512 = true := by decide +kernel
theorem ratio5 : affineVertexRatioPacketCompute row nodes 128 640 = true := by decide +kernel
theorem ratio6 : affineVertexRatioPacketCompute row nodes 128 768 = true := by decide +kernel
theorem ratio7 : affineVertexRatioPacketCompute row nodes 128 896 = true := by decide +kernel
theorem ratio8 : affineVertexRatioPacketCompute row nodes 128 1024 = true := by decide +kernel
theorem ratio9 : affineVertexRatioPacketCompute row nodes 128 1152 = true := by decide +kernel
theorem ratio10 : affineVertexRatioPacketCompute row nodes 128 1280 = true := by decide +kernel
theorem ratio11 : affineVertexRatioPacketCompute row nodes 128 1408 = true := by decide +kernel
theorem ratio12 : affineVertexRatioPacketCompute row nodes 128 1536 = true := by decide +kernel
theorem ratio13 : affineVertexRatioPacketCompute row nodes 128 1664 = true := by decide +kernel
theorem ratio14 : affineVertexRatioPacketCompute row nodes 128 1792 = true := by decide +kernel
theorem ratio15 : affineVertexRatioPacketCompute row nodes 128 1920 = true := by decide +kernel
theorem ratio16 : affineVertexRatioPacketCompute row nodes 128 2048 = true := by decide +kernel
theorem ratio17 : affineVertexRatioPacketCompute row nodes 128 2176 = true := by decide +kernel
theorem ratio18 : affineVertexRatioPacketCompute row nodes 128 2304 = true := by decide +kernel
theorem ratio19 : affineVertexRatioPacketCompute row nodes 128 2432 = true := by decide +kernel
theorem ratio20 : affineVertexRatioPacketCompute row nodes 128 2560 = true := by decide +kernel
theorem ratio21 : affineVertexRatioPacketCompute row nodes 128 2688 = true := by decide +kernel
theorem ratio22 : affineVertexRatioPacketCompute row nodes 128 2816 = true := by decide +kernel
theorem ratio23 : affineVertexRatioPacketCompute row nodes 128 2944 = true := by decide +kernel
end Favard.CoarseTangent331616
