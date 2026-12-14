import Favard.DualRowsShard3000Data

namespace Favard.DualRows
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000000
theorem row3000Sharded_vertex_0192 : packetShard (fun n e => affineVertexVec row3000Sharded row3000Vertices n e) 49153 192 1 := by
  refine ⟨?_, by decide +kernel⟩
  trivial
end Favard.DualRows
