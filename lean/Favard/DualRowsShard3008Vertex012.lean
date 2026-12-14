import Favard.DualRowsShard3008Data

namespace Favard.DualRows
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000000
theorem row3008Sharded_vertex_0192 : packetShard (fun n e => affineVertexVec row3008Sharded row3008Vertices n e) 49153 192 1 := by
  refine ⟨?_, by decide +kernel⟩
  trivial
end Favard.DualRows
