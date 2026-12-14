import Favard.DualRowsShard304Positive000
import Favard.DualRowsShard304Vertex000
import Favard.DualRowsShard304Edge000
import Favard.DualRowsShard304Cell000

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row304Sharded_checked : Checked row304Sharded := by
  refine checked_packed_vertices_split row304Sharded row304Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (by trivial) row304Sharded_positive_0000)
  · exact (joinPacketShard (by trivial) row304Sharded_vertex_0000)
  · exact (joinPacketShard (by trivial) row304Sharded_edge_0000)
  · exact (joinPacketShard (by trivial) row304Sharded_cell_0000)
end Favard.DualRows
