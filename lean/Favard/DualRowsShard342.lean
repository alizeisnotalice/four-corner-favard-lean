import Favard.DualRowsShard342Positive000
import Favard.DualRowsShard342Positive001
import Favard.DualRowsShard342Vertex000
import Favard.DualRowsShard342Vertex001
import Favard.DualRowsShard342Vertex002
import Favard.DualRowsShard342Vertex003
import Favard.DualRowsShard342Vertex004
import Favard.DualRowsShard342Vertex005
import Favard.DualRowsShard342Edge000
import Favard.DualRowsShard342Edge001
import Favard.DualRowsShard342Cell000
import Favard.DualRowsShard342Cell001

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row342Sharded_checked : Checked row342Sharded := by
  refine checked_packed_vertices_split row342Sharded row342Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (joinBlockShard (by trivial) row342Sharded_positive_0000) row342Sharded_positive_0096)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row342Sharded_vertex_0000) row342Sharded_vertex_0016) row342Sharded_vertex_0032) row342Sharded_vertex_0048) row342Sharded_vertex_0064) row342Sharded_vertex_0080)
  · exact (joinPacketShard (joinPacketShard (by trivial) row342Sharded_edge_0000) row342Sharded_edge_0048)
  · exact (joinPacketShard (joinPacketShard (by trivial) row342Sharded_cell_0000) row342Sharded_cell_0016)
end Favard.DualRows
