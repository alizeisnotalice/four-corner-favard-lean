import Favard.DualRowsShard311Positive000
import Favard.DualRowsShard311Vertex000
import Favard.DualRowsShard311Edge000
import Favard.DualRowsShard311Cell000

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row311Sharded_checked : Checked row311Sharded := by
  refine checked_packed_vertices_split row311Sharded row311Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (by trivial) row311Sharded_positive_0000)
  · exact (joinPacketShard (by trivial) row311Sharded_vertex_0000)
  · exact (joinPacketShard (by trivial) row311Sharded_edge_0000)
  · exact (joinPacketShard (by trivial) row311Sharded_cell_0000)
end Favard.DualRows
