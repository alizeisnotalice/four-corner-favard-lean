import Favard.DualRowsShard3026Data

namespace Favard.DualRows
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000000
theorem row3026Sharded_cell_0016 : packetShard (fun n e => splitCellVec row3026Sharded n e) 4608 16 2 := by
  refine ⟨?_, by decide +kernel⟩
  refine ⟨?_, by decide +kernel⟩
  trivial
end Favard.DualRows
