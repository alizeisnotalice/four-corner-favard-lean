import Favard.DualRowsShard3055Data

namespace Favard.DualRows
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000000
theorem row3055Sharded_vertex_0144 : packetShard (fun n e => affineVertexVec row3055Sharded row3055Vertices n e) 36865 144 1 := by
  refine ⟨?_, by decide +kernel⟩
  trivial
end Favard.DualRows
