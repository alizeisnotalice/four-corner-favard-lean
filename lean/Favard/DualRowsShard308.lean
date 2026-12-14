import Favard.DualRowsShard308Positive000
import Favard.DualRowsShard308Vertex000
import Favard.DualRowsShard308Edge000
import Favard.DualRowsShard308Cell000

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row308Sharded_checked : Checked row308Sharded := by
  refine checked_packed_vertices_split row308Sharded row308Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (by trivial) row308Sharded_positive_0000)
  · exact (joinPacketShard (by trivial) row308Sharded_vertex_0000)
  · exact (joinPacketShard (by trivial) row308Sharded_edge_0000)
  · exact (joinPacketShard (by trivial) row308Sharded_cell_0000)
end Favard.DualRows
