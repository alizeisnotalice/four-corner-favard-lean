import Favard.DualRowsShard289Positive000
import Favard.DualRowsShard289Vertex000
import Favard.DualRowsShard289Edge000
import Favard.DualRowsShard289Cell000

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row289Sharded_checked : Checked row289Sharded := by
  refine checked_packed_vertices_split row289Sharded row289Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (by trivial) row289Sharded_positive_0000)
  · exact (joinPacketShard (by trivial) row289Sharded_vertex_0000)
  · exact (joinPacketShard (by trivial) row289Sharded_edge_0000)
  · exact (joinPacketShard (by trivial) row289Sharded_cell_0000)
end Favard.DualRows
