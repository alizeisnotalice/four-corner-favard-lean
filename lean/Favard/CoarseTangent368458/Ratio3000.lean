import Favard.CoarseTangent368458.Data
import Favard.DualPower17ScalarCompute
namespace Favard.CoarseTangent368458
open DualRows DualPower17 PackedLanes
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem ratio3000 : vertexRatioPacketCompute row nodes 128 384000 = true := by decide +kernel
theorem ratio3001 : vertexRatioPacketCompute row nodes 128 384128 = true := by decide +kernel
theorem ratio3002 : vertexRatioPacketCompute row nodes 128 384256 = true := by decide +kernel
theorem ratio3003 : vertexRatioPacketCompute row nodes 128 384384 = true := by decide +kernel
theorem ratio3004 : vertexRatioPacketCompute row nodes 128 384512 = true := by decide +kernel
theorem ratio3005 : vertexRatioPacketCompute row nodes 128 384640 = true := by decide +kernel
theorem ratio3006 : vertexRatioPacketCompute row nodes 128 384768 = true := by decide +kernel
theorem ratio3007 : vertexRatioPacketCompute row nodes 128 384896 = true := by decide +kernel
theorem ratio3008 : vertexRatioPacketCompute row nodes 128 385024 = true := by decide +kernel
theorem ratio3009 : vertexRatioPacketCompute row nodes 128 385152 = true := by decide +kernel
theorem ratio3010 : vertexRatioPacketCompute row nodes 128 385280 = true := by decide +kernel
theorem ratio3011 : vertexRatioPacketCompute row nodes 128 385408 = true := by decide +kernel
theorem ratio3012 : vertexRatioPacketCompute row nodes 128 385536 = true := by decide +kernel
theorem ratio3013 : vertexRatioPacketCompute row nodes 128 385664 = true := by decide +kernel
theorem ratio3014 : vertexRatioPacketCompute row nodes 128 385792 = true := by decide +kernel
theorem ratio3015 : vertexRatioPacketCompute row nodes 128 385920 = true := by decide +kernel
theorem ratio3016 : vertexRatioPacketCompute row nodes 128 386048 = true := by decide +kernel
theorem ratio3017 : vertexRatioPacketCompute row nodes 128 386176 = true := by decide +kernel
theorem ratio3018 : vertexRatioPacketCompute row nodes 128 386304 = true := by decide +kernel
theorem ratio3019 : vertexRatioPacketCompute row nodes 128 386432 = true := by decide +kernel
theorem ratio3020 : vertexRatioPacketCompute row nodes 128 386560 = true := by decide +kernel
theorem ratio3021 : vertexRatioPacketCompute row nodes 128 386688 = true := by decide +kernel
theorem ratio3022 : vertexRatioPacketCompute row nodes 128 386816 = true := by decide +kernel
theorem ratio3023 : vertexRatioPacketCompute row nodes 128 386944 = true := by decide +kernel
end Favard.CoarseTangent368458
