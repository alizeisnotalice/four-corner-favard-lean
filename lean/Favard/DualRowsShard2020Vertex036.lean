import Favard.DualRowsShard2020Data

namespace Favard.DualRows
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000000
theorem row2020Sharded_vertex_0576 : packetShard (fun n e => affineVertexVec row2020Sharded row2020Vertices n e) 147457 576 1 := by
  refine ⟨?_, by decide +kernel⟩
  trivial
end Favard.DualRows
