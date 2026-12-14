import Favard.DualRowsShard302Positive000
import Favard.DualRowsShard302Vertex000
import Favard.DualRowsShard302Edge000
import Favard.DualRowsShard302Cell000

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row302Sharded_checked : Checked row302Sharded := by
  refine checked_packed_vertices_split row302Sharded row302Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (by trivial) row302Sharded_positive_0000)
  · exact (joinPacketShard (by trivial) row302Sharded_vertex_0000)
  · exact (joinPacketShard (by trivial) row302Sharded_edge_0000)
  · exact (joinPacketShard (by trivial) row302Sharded_cell_0000)
end Favard.DualRows
