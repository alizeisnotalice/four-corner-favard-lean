import Favard.DualRowsShard295Positive000
import Favard.DualRowsShard295Vertex000
import Favard.DualRowsShard295Edge000
import Favard.DualRowsShard295Cell000

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row295Sharded_checked : Checked row295Sharded := by
  refine checked_packed_vertices_split row295Sharded row295Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (by trivial) row295Sharded_positive_0000)
  · exact (joinPacketShard (by trivial) row295Sharded_vertex_0000)
  · exact (joinPacketShard (by trivial) row295Sharded_edge_0000)
  · exact (joinPacketShard (by trivial) row295Sharded_cell_0000)
end Favard.DualRows
