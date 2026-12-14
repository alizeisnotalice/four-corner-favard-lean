import Favard.DualRowsShard2036Data

namespace Favard.DualRows
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000000
theorem row2036Sharded_vertex_0864 : packetShard (fun n e => affineVertexVec row2036Sharded row2036Vertices n e) 221185 864 1 := by
  refine ⟨?_, by decide +kernel⟩
  trivial
end Favard.DualRows
