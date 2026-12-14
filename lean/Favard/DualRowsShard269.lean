import Favard.DualRowsShard269Positive000
import Favard.DualRowsShard269Vertex000
import Favard.DualRowsShard269Edge000
import Favard.DualRowsShard269Cell000

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row269Sharded_checked : Checked row269Sharded := by
  refine checked_packed_vertices_split row269Sharded row269Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (by trivial) row269Sharded_positive_0000)
  · exact (joinPacketShard (by trivial) row269Sharded_vertex_0000)
  · exact (joinPacketShard (by trivial) row269Sharded_edge_0000)
  · exact (joinPacketShard (by trivial) row269Sharded_cell_0000)
end Favard.DualRows
