import Favard.DualRowsShard263Positive000
import Favard.DualRowsShard263Vertex000
import Favard.DualRowsShard263Edge000
import Favard.DualRowsShard263Cell000

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row263Sharded_checked : Checked row263Sharded := by
  refine checked_packed_vertices_split row263Sharded row263Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (by trivial) row263Sharded_positive_0000)
  · exact (joinPacketShard (by trivial) row263Sharded_vertex_0000)
  · exact (joinPacketShard (by trivial) row263Sharded_edge_0000)
  · exact (joinPacketShard (by trivial) row263Sharded_cell_0000)
end Favard.DualRows
