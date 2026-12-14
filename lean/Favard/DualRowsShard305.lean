import Favard.DualRowsShard305Positive000
import Favard.DualRowsShard305Vertex000
import Favard.DualRowsShard305Edge000
import Favard.DualRowsShard305Cell000

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row305Sharded_checked : Checked row305Sharded := by
  refine checked_packed_vertices_split row305Sharded row305Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (by trivial) row305Sharded_positive_0000)
  · exact (joinPacketShard (by trivial) row305Sharded_vertex_0000)
  · exact (joinPacketShard (by trivial) row305Sharded_edge_0000)
  · exact (joinPacketShard (by trivial) row305Sharded_cell_0000)
end Favard.DualRows
