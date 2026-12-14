import Favard.DualRowsShard307Positive000
import Favard.DualRowsShard307Vertex000
import Favard.DualRowsShard307Edge000
import Favard.DualRowsShard307Cell000

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row307Sharded_checked : Checked row307Sharded := by
  refine checked_packed_vertices_split row307Sharded row307Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (by trivial) row307Sharded_positive_0000)
  · exact (joinPacketShard (by trivial) row307Sharded_vertex_0000)
  · exact (joinPacketShard (by trivial) row307Sharded_edge_0000)
  · exact (joinPacketShard (by trivial) row307Sharded_cell_0000)
end Favard.DualRows
