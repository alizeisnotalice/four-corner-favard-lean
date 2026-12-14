import Favard.DualRowsShard316Positive000
import Favard.DualRowsShard316Vertex000
import Favard.DualRowsShard316Edge000
import Favard.DualRowsShard316Cell000

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row316Sharded_checked : Checked row316Sharded := by
  refine checked_packed_vertices_split row316Sharded row316Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (by trivial) row316Sharded_positive_0000)
  · exact (joinPacketShard (by trivial) row316Sharded_vertex_0000)
  · exact (joinPacketShard (by trivial) row316Sharded_edge_0000)
  · exact (joinPacketShard (by trivial) row316Sharded_cell_0000)
end Favard.DualRows
