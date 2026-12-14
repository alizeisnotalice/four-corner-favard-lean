import Favard.DualRowsShard306Positive000
import Favard.DualRowsShard306Vertex000
import Favard.DualRowsShard306Edge000
import Favard.DualRowsShard306Cell000

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row306Sharded_checked : Checked row306Sharded := by
  refine checked_packed_vertices_split row306Sharded row306Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (by trivial) row306Sharded_positive_0000)
  · exact (joinPacketShard (by trivial) row306Sharded_vertex_0000)
  · exact (joinPacketShard (by trivial) row306Sharded_edge_0000)
  · exact (joinPacketShard (by trivial) row306Sharded_cell_0000)
end Favard.DualRows
