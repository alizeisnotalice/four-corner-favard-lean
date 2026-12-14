import Favard.CoarseTangent184227.Data
import Favard.DualPower17ScalarCompute
namespace Favard.CoarseTangent184227
open DualRows DualPower17 PackedLanes
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem ratio0 : vertexRatioPacketCompute row nodes 128 0 = true := by decide +kernel
theorem ratio1 : vertexRatioPacketCompute row nodes 128 128 = true := by decide +kernel
theorem ratio2 : vertexRatioPacketCompute row nodes 128 256 = true := by decide +kernel
theorem ratio3 : vertexRatioPacketCompute row nodes 128 384 = true := by decide +kernel
theorem ratio4 : vertexRatioPacketCompute row nodes 128 512 = true := by decide +kernel
theorem ratio5 : vertexRatioPacketCompute row nodes 128 640 = true := by decide +kernel
theorem ratio6 : vertexRatioPacketCompute row nodes 128 768 = true := by decide +kernel
theorem ratio7 : vertexRatioPacketCompute row nodes 128 896 = true := by decide +kernel
theorem ratio8 : vertexRatioPacketCompute row nodes 128 1024 = true := by decide +kernel
theorem ratio9 : vertexRatioPacketCompute row nodes 128 1152 = true := by decide +kernel
theorem ratio10 : vertexRatioPacketCompute row nodes 128 1280 = true := by decide +kernel
theorem ratio11 : vertexRatioPacketCompute row nodes 128 1408 = true := by decide +kernel
theorem ratio12 : vertexRatioPacketCompute row nodes 128 1536 = true := by decide +kernel
theorem ratio13 : vertexRatioPacketCompute row nodes 128 1664 = true := by decide +kernel
theorem ratio14 : vertexRatioPacketCompute row nodes 128 1792 = true := by decide +kernel
theorem ratio15 : vertexRatioPacketCompute row nodes 128 1920 = true := by decide +kernel
theorem ratio16 : vertexRatioPacketCompute row nodes 128 2048 = true := by decide +kernel
theorem ratio17 : vertexRatioPacketCompute row nodes 128 2176 = true := by decide +kernel
theorem ratio18 : vertexRatioPacketCompute row nodes 128 2304 = true := by decide +kernel
theorem ratio19 : vertexRatioPacketCompute row nodes 128 2432 = true := by decide +kernel
theorem ratio20 : vertexRatioPacketCompute row nodes 128 2560 = true := by decide +kernel
theorem ratio21 : vertexRatioPacketCompute row nodes 128 2688 = true := by decide +kernel
theorem ratio22 : vertexRatioPacketCompute row nodes 128 2816 = true := by decide +kernel
theorem ratio23 : vertexRatioPacketCompute row nodes 128 2944 = true := by decide +kernel
theorem ratio24 : vertexRatioPacketCompute row nodes 128 3072 = true := by decide +kernel
theorem ratio25 : vertexRatioPacketCompute row nodes 128 3200 = true := by decide +kernel
theorem ratio26 : vertexRatioPacketCompute row nodes 128 3328 = true := by decide +kernel
theorem ratio27 : vertexRatioPacketCompute row nodes 128 3456 = true := by decide +kernel
theorem ratio28 : vertexRatioPacketCompute row nodes 128 3584 = true := by decide +kernel
theorem ratio29 : vertexRatioPacketCompute row nodes 128 3712 = true := by decide +kernel
theorem ratio30 : vertexRatioPacketCompute row nodes 128 3840 = true := by decide +kernel
theorem ratio31 : vertexRatioPacketCompute row nodes 128 3968 = true := by decide +kernel
end Favard.CoarseTangent184227
