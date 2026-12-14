import Favard.DualRowsShard3034Positive000
import Favard.DualRowsShard3034Positive001
import Favard.DualRowsShard3034Vertex000
import Favard.DualRowsShard3034Vertex001
import Favard.DualRowsShard3034Vertex002
import Favard.DualRowsShard3034Vertex003
import Favard.DualRowsShard3034Vertex004
import Favard.DualRowsShard3034Vertex005
import Favard.DualRowsShard3034Edge000
import Favard.DualRowsShard3034Edge001
import Favard.DualRowsShard3034Cell000
import Favard.DualRowsShard3034Cell001

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row3034Sharded_checked : Checked row3034Sharded := by
  refine checked_packed_vertices_affine_split row3034Sharded row3034Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (joinBlockShard (by trivial) row3034Sharded_positive_0000) row3034Sharded_positive_0096)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row3034Sharded_vertex_0000) row3034Sharded_vertex_0016) row3034Sharded_vertex_0032) row3034Sharded_vertex_0048) row3034Sharded_vertex_0064) row3034Sharded_vertex_0080)
  · exact (joinPacketShard (joinPacketShard (by trivial) row3034Sharded_edge_0000) row3034Sharded_edge_0048)
  · exact (joinPacketShard (joinPacketShard (by trivial) row3034Sharded_cell_0000) row3034Sharded_cell_0016)
end Favard.DualRows
