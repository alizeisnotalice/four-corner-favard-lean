import Favard.DualRowsShard318Positive000
import Favard.DualRowsShard318Vertex000
import Favard.DualRowsShard318Edge000
import Favard.DualRowsShard318Cell000

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row318Sharded_checked : Checked row318Sharded := by
  refine checked_packed_vertices_split row318Sharded row318Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (by trivial) row318Sharded_positive_0000)
  · exact (joinPacketShard (by trivial) row318Sharded_vertex_0000)
  · exact (joinPacketShard (by trivial) row318Sharded_edge_0000)
  · exact (joinPacketShard (by trivial) row318Sharded_cell_0000)
end Favard.DualRows
