import Favard.DualRowsShard292Positive000
import Favard.DualRowsShard292Vertex000
import Favard.DualRowsShard292Edge000
import Favard.DualRowsShard292Cell000

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row292Sharded_checked : Checked row292Sharded := by
  refine checked_packed_vertices_split row292Sharded row292Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (by trivial) row292Sharded_positive_0000)
  · exact (joinPacketShard (by trivial) row292Sharded_vertex_0000)
  · exact (joinPacketShard (by trivial) row292Sharded_edge_0000)
  · exact (joinPacketShard (by trivial) row292Sharded_cell_0000)
end Favard.DualRows
