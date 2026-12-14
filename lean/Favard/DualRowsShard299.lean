import Favard.DualRowsShard299Positive000
import Favard.DualRowsShard299Vertex000
import Favard.DualRowsShard299Edge000
import Favard.DualRowsShard299Cell000

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row299Sharded_checked : Checked row299Sharded := by
  refine checked_packed_vertices_split row299Sharded row299Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (by trivial) row299Sharded_positive_0000)
  · exact (joinPacketShard (by trivial) row299Sharded_vertex_0000)
  · exact (joinPacketShard (by trivial) row299Sharded_edge_0000)
  · exact (joinPacketShard (by trivial) row299Sharded_cell_0000)
end Favard.DualRows
