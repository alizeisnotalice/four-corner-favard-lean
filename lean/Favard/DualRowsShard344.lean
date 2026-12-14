import Favard.DualRowsShard344Positive000
import Favard.DualRowsShard344Positive001
import Favard.DualRowsShard344Vertex000
import Favard.DualRowsShard344Vertex001
import Favard.DualRowsShard344Vertex002
import Favard.DualRowsShard344Vertex003
import Favard.DualRowsShard344Vertex004
import Favard.DualRowsShard344Vertex005
import Favard.DualRowsShard344Edge000
import Favard.DualRowsShard344Edge001
import Favard.DualRowsShard344Cell000
import Favard.DualRowsShard344Cell001

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row344Sharded_checked : Checked row344Sharded := by
  refine checked_packed_vertices_split row344Sharded row344Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (joinBlockShard (by trivial) row344Sharded_positive_0000) row344Sharded_positive_0096)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row344Sharded_vertex_0000) row344Sharded_vertex_0016) row344Sharded_vertex_0032) row344Sharded_vertex_0048) row344Sharded_vertex_0064) row344Sharded_vertex_0080)
  · exact (joinPacketShard (joinPacketShard (by trivial) row344Sharded_edge_0000) row344Sharded_edge_0048)
  · exact (joinPacketShard (joinPacketShard (by trivial) row344Sharded_cell_0000) row344Sharded_cell_0016)
end Favard.DualRows
