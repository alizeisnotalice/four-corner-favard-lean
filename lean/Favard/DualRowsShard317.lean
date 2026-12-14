import Favard.DualRowsShard317Positive000
import Favard.DualRowsShard317Vertex000
import Favard.DualRowsShard317Edge000
import Favard.DualRowsShard317Cell000

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row317Sharded_checked : Checked row317Sharded := by
  refine checked_packed_vertices_split row317Sharded row317Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (by trivial) row317Sharded_positive_0000)
  · exact (joinPacketShard (by trivial) row317Sharded_vertex_0000)
  · exact (joinPacketShard (by trivial) row317Sharded_edge_0000)
  · exact (joinPacketShard (by trivial) row317Sharded_cell_0000)
end Favard.DualRows
