import Favard.DualRowsShard363Positive000
import Favard.DualRowsShard363Positive001
import Favard.DualRowsShard363Vertex000
import Favard.DualRowsShard363Vertex001
import Favard.DualRowsShard363Vertex002
import Favard.DualRowsShard363Edge000
import Favard.DualRowsShard363Edge001
import Favard.DualRowsShard363Cell000

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row363Sharded_checked : Checked row363Sharded := by
  refine checked_packed_vertices_split row363Sharded row363Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (joinBlockShard (by trivial) row363Sharded_positive_0000) row363Sharded_positive_0096)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row363Sharded_vertex_0000) row363Sharded_vertex_0032) row363Sharded_vertex_0064)
  · exact (joinPacketShard (joinPacketShard (by trivial) row363Sharded_edge_0000) row363Sharded_edge_0048)
  · exact (joinPacketShard (by trivial) row363Sharded_cell_0000)
end Favard.DualRows
