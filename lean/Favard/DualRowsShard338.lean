import Favard.DualRowsShard338Positive000
import Favard.DualRowsShard338Positive001
import Favard.DualRowsShard338Vertex000
import Favard.DualRowsShard338Vertex001
import Favard.DualRowsShard338Vertex002
import Favard.DualRowsShard338Vertex003
import Favard.DualRowsShard338Vertex004
import Favard.DualRowsShard338Vertex005
import Favard.DualRowsShard338Edge000
import Favard.DualRowsShard338Edge001
import Favard.DualRowsShard338Cell000
import Favard.DualRowsShard338Cell001

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row338Sharded_checked : Checked row338Sharded := by
  refine checked_packed_vertices_split row338Sharded row338Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (joinBlockShard (by trivial) row338Sharded_positive_0000) row338Sharded_positive_0096)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row338Sharded_vertex_0000) row338Sharded_vertex_0016) row338Sharded_vertex_0032) row338Sharded_vertex_0048) row338Sharded_vertex_0064) row338Sharded_vertex_0080)
  · exact (joinPacketShard (joinPacketShard (by trivial) row338Sharded_edge_0000) row338Sharded_edge_0048)
  · exact (joinPacketShard (joinPacketShard (by trivial) row338Sharded_cell_0000) row338Sharded_cell_0016)
end Favard.DualRows
