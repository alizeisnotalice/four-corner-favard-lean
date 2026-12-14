import Favard.DualRowsShard312Positive000
import Favard.DualRowsShard312Vertex000
import Favard.DualRowsShard312Edge000
import Favard.DualRowsShard312Cell000

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row312Sharded_checked : Checked row312Sharded := by
  refine checked_packed_vertices_split row312Sharded row312Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (by trivial) row312Sharded_positive_0000)
  · exact (joinPacketShard (by trivial) row312Sharded_vertex_0000)
  · exact (joinPacketShard (by trivial) row312Sharded_edge_0000)
  · exact (joinPacketShard (by trivial) row312Sharded_cell_0000)
end Favard.DualRows
