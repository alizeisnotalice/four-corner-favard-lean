import Favard.DualRowsShard320Positive000
import Favard.DualRowsShard320Vertex000
import Favard.DualRowsShard320Edge000
import Favard.DualRowsShard320Cell000

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row320Sharded_checked : Checked row320Sharded := by
  refine checked_packed_vertices_split row320Sharded row320Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (by trivial) row320Sharded_positive_0000)
  · exact (joinPacketShard (by trivial) row320Sharded_vertex_0000)
  · exact (joinPacketShard (by trivial) row320Sharded_edge_0000)
  · exact (joinPacketShard (by trivial) row320Sharded_cell_0000)
end Favard.DualRows
