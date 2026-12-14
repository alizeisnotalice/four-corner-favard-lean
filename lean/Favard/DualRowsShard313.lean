import Favard.DualRowsShard313Positive000
import Favard.DualRowsShard313Vertex000
import Favard.DualRowsShard313Edge000
import Favard.DualRowsShard313Cell000

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row313Sharded_checked : Checked row313Sharded := by
  refine checked_packed_vertices_split row313Sharded row313Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (by trivial) row313Sharded_positive_0000)
  · exact (joinPacketShard (by trivial) row313Sharded_vertex_0000)
  · exact (joinPacketShard (by trivial) row313Sharded_edge_0000)
  · exact (joinPacketShard (by trivial) row313Sharded_cell_0000)
end Favard.DualRows
