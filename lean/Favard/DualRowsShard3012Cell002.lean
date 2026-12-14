import Favard.DualRowsShard3012Data

namespace Favard.DualRows
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000000
theorem row3012Sharded_cell_0032 : packetShard (fun n e => splitCellVec row3012Sharded n e) 18432 32 16 := by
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
