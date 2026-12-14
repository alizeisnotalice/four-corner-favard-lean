import Favard.CoarseTangent64384.Data
import Favard.DualPower17Packet
namespace Favard.CoarseTangent64384
open DualRows DualPower17 PackedLanes
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem cell320 : tangentCellPacketOK row low high bound 128 40960 = true := by decide +kernel
theorem cell321 : tangentCellPacketOK row low high bound 128 41088 = true := by decide +kernel
theorem cell322 : tangentCellPacketOK row low high bound 128 41216 = true := by decide +kernel
theorem cell323 : tangentCellPacketOK row low high bound 128 41344 = true := by decide +kernel
theorem cell324 : tangentCellPacketOK row low high bound 128 41472 = true := by decide +kernel
theorem cell325 : tangentCellPacketOK row low high bound 128 41600 = true := by decide +kernel
theorem cell326 : tangentCellPacketOK row low high bound 128 41728 = true := by decide +kernel
theorem cell327 : tangentCellPacketOK row low high bound 128 41856 = true := by decide +kernel
theorem cell328 : tangentCellPacketOK row low high bound 128 41984 = true := by decide +kernel
theorem cell329 : tangentCellPacketOK row low high bound 128 42112 = true := by decide +kernel
theorem cell330 : tangentCellPacketOK row low high bound 128 42240 = true := by decide +kernel
theorem cell331 : tangentCellPacketOK row low high bound 128 42368 = true := by decide +kernel
theorem cell332 : tangentCellPacketOK row low high bound 128 42496 = true := by decide +kernel
theorem cell333 : tangentCellPacketOK row low high bound 128 42624 = true := by decide +kernel
theorem cell334 : tangentCellPacketOK row low high bound 128 42752 = true := by decide +kernel
theorem cell335 : tangentCellPacketOK row low high bound 128 42880 = true := by decide +kernel
end Favard.CoarseTangent64384
