import Favard.DualRowsShard321Positive000
import Favard.DualRowsShard321Vertex000
import Favard.DualRowsShard321Edge000
import Favard.DualRowsShard321Cell000

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row321Sharded_checked : Checked row321Sharded := by
  refine checked_packed_vertices_split row321Sharded row321Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (by trivial) row321Sharded_positive_0000)
  · exact (joinPacketShard (by trivial) row321Sharded_vertex_0000)
  · exact (joinPacketShard (by trivial) row321Sharded_edge_0000)
  · exact (joinPacketShard (by trivial) row321Sharded_cell_0000)
end Favard.DualRows
