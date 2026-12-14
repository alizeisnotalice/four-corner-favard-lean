import Favard.DualRowsShard2008Data

namespace Favard.DualRows
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000000
theorem row2008Sharded_cell_0048 : packetShard (fun n e => splitCellVec row2008Sharded n e) 20480 48 16 := by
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
