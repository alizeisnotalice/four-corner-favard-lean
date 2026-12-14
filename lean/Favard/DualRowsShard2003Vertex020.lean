import Favard.DualRowsShard2003Data

namespace Favard.DualRows
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000000
theorem row2003Sharded_vertex_0320 : packetShard (fun n e => affineVertexVec row2003Sharded row2003Vertices n e) 81921 320 1 := by
  refine ⟨?_, by decide +kernel⟩
  trivial
end Favard.DualRows
