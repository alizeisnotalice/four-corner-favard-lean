import Favard.DualRowsShard294Positive000
import Favard.DualRowsShard294Vertex000
import Favard.DualRowsShard294Edge000
import Favard.DualRowsShard294Cell000

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row294Sharded_checked : Checked row294Sharded := by
  refine checked_packed_vertices_split row294Sharded row294Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (by trivial) row294Sharded_positive_0000)
  · exact (joinPacketShard (by trivial) row294Sharded_vertex_0000)
  · exact (joinPacketShard (by trivial) row294Sharded_edge_0000)
  · exact (joinPacketShard (by trivial) row294Sharded_cell_0000)
end Favard.DualRows
