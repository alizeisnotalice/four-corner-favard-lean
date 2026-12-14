import Favard.DualRowsShard296Positive000
import Favard.DualRowsShard296Vertex000
import Favard.DualRowsShard296Edge000
import Favard.DualRowsShard296Cell000

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row296Sharded_checked : Checked row296Sharded := by
  refine checked_packed_vertices_split row296Sharded row296Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (by trivial) row296Sharded_positive_0000)
  · exact (joinPacketShard (by trivial) row296Sharded_vertex_0000)
  · exact (joinPacketShard (by trivial) row296Sharded_edge_0000)
  · exact (joinPacketShard (by trivial) row296Sharded_cell_0000)
end Favard.DualRows
