import Favard.DualRowsShard290Positive000
import Favard.DualRowsShard290Vertex000
import Favard.DualRowsShard290Edge000
import Favard.DualRowsShard290Cell000

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row290Sharded_checked : Checked row290Sharded := by
  refine checked_packed_vertices_split row290Sharded row290Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (by trivial) row290Sharded_positive_0000)
  · exact (joinPacketShard (by trivial) row290Sharded_vertex_0000)
  · exact (joinPacketShard (by trivial) row290Sharded_edge_0000)
  · exact (joinPacketShard (by trivial) row290Sharded_cell_0000)
end Favard.DualRows
