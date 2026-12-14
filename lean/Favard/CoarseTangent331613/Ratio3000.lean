import Favard.CoarseTangent331613.Data
import Favard.DualPower17AffineScalarCompute
namespace Favard.CoarseTangent331613
open DualRows DualPower17 PackedLanes
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem ratio3000 : affineVertexRatioPacketCompute row nodes 128 384000 = true := by decide +kernel
theorem ratio3001 : affineVertexRatioPacketCompute row nodes 128 384128 = true := by decide +kernel
theorem ratio3002 : affineVertexRatioPacketCompute row nodes 128 384256 = true := by decide +kernel
theorem ratio3003 : affineVertexRatioPacketCompute row nodes 128 384384 = true := by decide +kernel
theorem ratio3004 : affineVertexRatioPacketCompute row nodes 128 384512 = true := by decide +kernel
theorem ratio3005 : affineVertexRatioPacketCompute row nodes 128 384640 = true := by decide +kernel
theorem ratio3006 : affineVertexRatioPacketCompute row nodes 128 384768 = true := by decide +kernel
theorem ratio3007 : affineVertexRatioPacketCompute row nodes 128 384896 = true := by decide +kernel
theorem ratio3008 : affineVertexRatioPacketCompute row nodes 128 385024 = true := by decide +kernel
theorem ratio3009 : affineVertexRatioPacketCompute row nodes 128 385152 = true := by decide +kernel
theorem ratio3010 : affineVertexRatioPacketCompute row nodes 128 385280 = true := by decide +kernel
theorem ratio3011 : affineVertexRatioPacketCompute row nodes 128 385408 = true := by decide +kernel
theorem ratio3012 : affineVertexRatioPacketCompute row nodes 128 385536 = true := by decide +kernel
theorem ratio3013 : affineVertexRatioPacketCompute row nodes 128 385664 = true := by decide +kernel
theorem ratio3014 : affineVertexRatioPacketCompute row nodes 128 385792 = true := by decide +kernel
theorem ratio3015 : affineVertexRatioPacketCompute row nodes 128 385920 = true := by decide +kernel
theorem ratio3016 : affineVertexRatioPacketCompute row nodes 128 386048 = true := by decide +kernel
theorem ratio3017 : affineVertexRatioPacketCompute row nodes 128 386176 = true := by decide +kernel
theorem ratio3018 : affineVertexRatioPacketCompute row nodes 128 386304 = true := by decide +kernel
theorem ratio3019 : affineVertexRatioPacketCompute row nodes 128 386432 = true := by decide +kernel
theorem ratio3020 : affineVertexRatioPacketCompute row nodes 128 386560 = true := by decide +kernel
theorem ratio3021 : affineVertexRatioPacketCompute row nodes 128 386688 = true := by decide +kernel
theorem ratio3022 : affineVertexRatioPacketCompute row nodes 128 386816 = true := by decide +kernel
theorem ratio3023 : affineVertexRatioPacketCompute row nodes 128 386944 = true := by decide +kernel
end Favard.CoarseTangent331613
