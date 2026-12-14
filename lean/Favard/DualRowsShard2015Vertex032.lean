import Favard.DualRowsShard2015Data

namespace Favard.DualRows
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000000
theorem row2015Sharded_vertex_0512 : packetShard (fun n e => affineVertexVec row2015Sharded row2015Vertices n e) 131073 512 1 := by
  refine ⟨?_, by decide +kernel⟩
  trivial
end Favard.DualRows
