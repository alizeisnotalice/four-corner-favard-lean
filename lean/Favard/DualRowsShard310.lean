import Favard.DualRowsShard310Positive000
import Favard.DualRowsShard310Vertex000
import Favard.DualRowsShard310Edge000
import Favard.DualRowsShard310Cell000

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row310Sharded_checked : Checked row310Sharded := by
  refine checked_packed_vertices_split row310Sharded row310Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (by trivial) row310Sharded_positive_0000)
  · exact (joinPacketShard (by trivial) row310Sharded_vertex_0000)
  · exact (joinPacketShard (by trivial) row310Sharded_edge_0000)
  · exact (joinPacketShard (by trivial) row310Sharded_cell_0000)
end Favard.DualRows
