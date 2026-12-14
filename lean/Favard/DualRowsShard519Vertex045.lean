import Favard.DualRowsShard519Data

namespace Favard.DualRows
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000000
theorem row519Sharded_vertex_0720 : packetShard (fun n e => vertexVec row519Sharded row519Vertices n e) 184321 720 1 := by
  refine ⟨?_, by decide +kernel⟩
  trivial
end Favard.DualRows
