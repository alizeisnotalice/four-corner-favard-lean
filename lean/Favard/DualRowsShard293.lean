import Favard.DualRowsShard293Positive000
import Favard.DualRowsShard293Vertex000
import Favard.DualRowsShard293Edge000
import Favard.DualRowsShard293Cell000

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row293Sharded_checked : Checked row293Sharded := by
  refine checked_packed_vertices_split row293Sharded row293Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (by trivial) row293Sharded_positive_0000)
  · exact (joinPacketShard (by trivial) row293Sharded_vertex_0000)
  · exact (joinPacketShard (by trivial) row293Sharded_edge_0000)
  · exact (joinPacketShard (by trivial) row293Sharded_cell_0000)
end Favard.DualRows
