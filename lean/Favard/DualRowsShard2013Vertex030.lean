import Favard.DualRowsShard2013Data

namespace Favard.DualRows
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000000
theorem row2013Sharded_vertex_0480 : packetShard (fun n e => affineVertexVec row2013Sharded row2013Vertices n e) 122881 480 1 := by
  refine ⟨?_, by decide +kernel⟩
  trivial
end Favard.DualRows
