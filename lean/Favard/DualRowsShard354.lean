import Favard.DualRowsShard354Positive000
import Favard.DualRowsShard354Positive001
import Favard.DualRowsShard354Vertex000
import Favard.DualRowsShard354Vertex001
import Favard.DualRowsShard354Vertex002
import Favard.DualRowsShard354Edge000
import Favard.DualRowsShard354Edge001
import Favard.DualRowsShard354Cell000

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row354Sharded_checked : Checked row354Sharded := by
  refine checked_packed_vertices_split row354Sharded row354Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (joinBlockShard (by trivial) row354Sharded_positive_0000) row354Sharded_positive_0096)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row354Sharded_vertex_0000) row354Sharded_vertex_0032) row354Sharded_vertex_0064)
  · exact (joinPacketShard (joinPacketShard (by trivial) row354Sharded_edge_0000) row354Sharded_edge_0048)
  · exact (joinPacketShard (by trivial) row354Sharded_cell_0000)
end Favard.DualRows
