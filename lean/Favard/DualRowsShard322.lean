import Favard.DualRowsShard322Positive000
import Favard.DualRowsShard322Vertex000
import Favard.DualRowsShard322Edge000
import Favard.DualRowsShard322Cell000

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row322Sharded_checked : Checked row322Sharded := by
  refine checked_packed_vertices_split row322Sharded row322Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (by trivial) row322Sharded_positive_0000)
  · exact (joinPacketShard (by trivial) row322Sharded_vertex_0000)
  · exact (joinPacketShard (by trivial) row322Sharded_edge_0000)
  · exact (joinPacketShard (by trivial) row322Sharded_cell_0000)
end Favard.DualRows
