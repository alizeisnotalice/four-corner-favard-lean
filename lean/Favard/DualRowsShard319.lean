import Favard.DualRowsShard319Positive000
import Favard.DualRowsShard319Vertex000
import Favard.DualRowsShard319Edge000
import Favard.DualRowsShard319Cell000

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row319Sharded_checked : Checked row319Sharded := by
  refine checked_packed_vertices_split row319Sharded row319Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (by trivial) row319Sharded_positive_0000)
  · exact (joinPacketShard (by trivial) row319Sharded_vertex_0000)
  · exact (joinPacketShard (by trivial) row319Sharded_edge_0000)
  · exact (joinPacketShard (by trivial) row319Sharded_cell_0000)
end Favard.DualRows
