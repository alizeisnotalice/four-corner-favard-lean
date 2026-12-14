import Favard.DualRowsShard3060Data

namespace Favard.DualRows
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000000
theorem row3060Sharded_vertex_0144 : packetShard (fun n e => affineVertexVec row3060Sharded row3060Vertices n e) 36865 144 1 := by
  refine ⟨?_, by decide +kernel⟩
  trivial
end Favard.DualRows
