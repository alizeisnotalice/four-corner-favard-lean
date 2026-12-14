import Favard.DualRowsShard300Positive000
import Favard.DualRowsShard300Vertex000
import Favard.DualRowsShard300Edge000
import Favard.DualRowsShard300Cell000

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row300Sharded_checked : Checked row300Sharded := by
  refine checked_packed_vertices_split row300Sharded row300Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (by trivial) row300Sharded_positive_0000)
  · exact (joinPacketShard (by trivial) row300Sharded_vertex_0000)
  · exact (joinPacketShard (by trivial) row300Sharded_edge_0000)
  · exact (joinPacketShard (by trivial) row300Sharded_cell_0000)
end Favard.DualRows
