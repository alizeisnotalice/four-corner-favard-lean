import Favard.DualRowsShard309Positive000
import Favard.DualRowsShard309Vertex000
import Favard.DualRowsShard309Edge000
import Favard.DualRowsShard309Cell000

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row309Sharded_checked : Checked row309Sharded := by
  refine checked_packed_vertices_split row309Sharded row309Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (by trivial) row309Sharded_positive_0000)
  · exact (joinPacketShard (by trivial) row309Sharded_vertex_0000)
  · exact (joinPacketShard (by trivial) row309Sharded_edge_0000)
  · exact (joinPacketShard (by trivial) row309Sharded_cell_0000)
end Favard.DualRows
