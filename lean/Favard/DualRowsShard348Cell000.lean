import Favard.DualRowsShard348Data

namespace Favard.DualRows
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000000
theorem row348Sharded_cell_0000 : packetShard (fun n e => splitCellVec row348Sharded n e) 5760 0 16 := by
  refine ⟨?_, by decide +kernel⟩
  refine ⟨?_, by decide +kernel⟩
  refine ⟨?_, by decide +kernel⟩
  refine ⟨?_, by decide +kernel⟩
  refine ⟨?_, by decide +kernel⟩
  refine ⟨?_, by decide +kernel⟩
  refine ⟨?_, by decide +kernel⟩
  refine ⟨?_, by decide +kernel⟩
  refine ⟨?_, by decide +kernel⟩
  refine ⟨?_, by decide +kernel⟩
  refine ⟨?_, by decide +kernel⟩
  refine ⟨?_, by decide +kernel⟩
  refine ⟨?_, by decide +kernel⟩
  refine ⟨?_, by decide +kernel⟩
  refine ⟨?_, by decide +kernel⟩
  refine ⟨?_, by decide +kernel⟩
  trivial
end Favard.DualRows
