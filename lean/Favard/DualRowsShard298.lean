import Favard.DualRowsShard298Positive000
import Favard.DualRowsShard298Vertex000
import Favard.DualRowsShard298Edge000
import Favard.DualRowsShard298Cell000

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row298Sharded_checked : Checked row298Sharded := by
  refine checked_packed_vertices_split row298Sharded row298Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (by trivial) row298Sharded_positive_0000)
  · exact (joinPacketShard (by trivial) row298Sharded_vertex_0000)
  · exact (joinPacketShard (by trivial) row298Sharded_edge_0000)
  · exact (joinPacketShard (by trivial) row298Sharded_cell_0000)
end Favard.DualRows
