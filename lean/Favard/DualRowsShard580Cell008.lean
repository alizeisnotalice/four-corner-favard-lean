import Favard.DualRowsShard580Data

namespace Favard.DualRows
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000000
theorem row580Sharded_cell_0128 : packetShard (fun n e => splitCellVec row580Sharded n e) 92160 128 16 := by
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
