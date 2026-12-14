import Favard.CoarseTangent276372.Data
import Favard.CorrelatedDualEdgePackets
namespace Favard.CoarseTangent276372
open DualRows
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem ratio0 : DualCorrelated.edgePacketOK row 128 0 = true := by decide +kernel
theorem ratio1 : DualCorrelated.edgePacketOK row 128 128 = true := by decide +kernel
theorem ratio2 : DualCorrelated.edgePacketOK row 128 256 = true := by decide +kernel
theorem ratio3 : DualCorrelated.edgePacketOK row 128 384 = true := by decide +kernel
theorem ratio4 : DualCorrelated.edgePacketOK row 128 512 = true := by decide +kernel
theorem ratio5 : DualCorrelated.edgePacketOK row 128 640 = true := by decide +kernel
theorem ratio6 : DualCorrelated.edgePacketOK row 128 768 = true := by decide +kernel
theorem ratio7 : DualCorrelated.edgePacketOK row 128 896 = true := by decide +kernel
theorem ratio8 : DualCorrelated.edgePacketOK row 128 1024 = true := by decide +kernel
theorem ratio9 : DualCorrelated.edgePacketOK row 128 1152 = true := by decide +kernel
theorem ratio10 : DualCorrelated.edgePacketOK row 128 1280 = true := by decide +kernel
theorem ratio11 : DualCorrelated.edgePacketOK row 128 1408 = true := by decide +kernel
theorem ratio12 : DualCorrelated.edgePacketOK row 128 1536 = true := by decide +kernel
theorem ratio13 : DualCorrelated.edgePacketOK row 128 1664 = true := by decide +kernel
theorem ratio14 : DualCorrelated.edgePacketOK row 128 1792 = true := by decide +kernel
theorem ratio15 : DualCorrelated.edgePacketOK row 128 1920 = true := by decide +kernel
theorem ratio16 : DualCorrelated.edgePacketOK row 128 2048 = true := by decide +kernel
theorem ratio17 : DualCorrelated.edgePacketOK row 128 2176 = true := by decide +kernel
theorem ratio18 : DualCorrelated.edgePacketOK row 128 2304 = true := by decide +kernel
theorem ratio19 : DualCorrelated.edgePacketOK row 128 2432 = true := by decide +kernel
theorem ratio20 : DualCorrelated.edgePacketOK row 128 2560 = true := by decide +kernel
theorem ratio21 : DualCorrelated.edgePacketOK row 128 2688 = true := by decide +kernel
theorem ratio22 : DualCorrelated.edgePacketOK row 128 2816 = true := by decide +kernel
theorem ratio23 : DualCorrelated.edgePacketOK row 128 2944 = true := by decide +kernel
end Favard.CoarseTangent276372
