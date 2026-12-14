import Favard.DualRowsShard315Positive000
import Favard.DualRowsShard315Vertex000
import Favard.DualRowsShard315Edge000
import Favard.DualRowsShard315Cell000

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row315Sharded_checked : Checked row315Sharded := by
  refine checked_packed_vertices_split row315Sharded row315Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (by trivial) row315Sharded_positive_0000)
  · exact (joinPacketShard (by trivial) row315Sharded_vertex_0000)
  · exact (joinPacketShard (by trivial) row315Sharded_edge_0000)
  · exact (joinPacketShard (by trivial) row315Sharded_cell_0000)
end Favard.DualRows
