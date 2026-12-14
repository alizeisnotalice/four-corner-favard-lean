import Favard.DualRowsShard3044Positive000
import Favard.DualRowsShard3044Positive001
import Favard.DualRowsShard3044Positive002
import Favard.DualRowsShard3044Vertex000
import Favard.DualRowsShard3044Vertex001
import Favard.DualRowsShard3044Vertex002
import Favard.DualRowsShard3044Vertex003
import Favard.DualRowsShard3044Vertex004
import Favard.DualRowsShard3044Vertex005
import Favard.DualRowsShard3044Vertex006
import Favard.DualRowsShard3044Vertex007
import Favard.DualRowsShard3044Edge000
import Favard.DualRowsShard3044Edge001
import Favard.DualRowsShard3044Edge002
import Favard.DualRowsShard3044Cell000
import Favard.DualRowsShard3044Cell001

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row3044Sharded_checked : Checked row3044Sharded := by
  refine checked_packed_vertices_affine_split row3044Sharded row3044Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (joinBlockShard (joinBlockShard (by trivial) row3044Sharded_positive_0000) row3044Sharded_positive_0096) row3044Sharded_positive_0192)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row3044Sharded_vertex_0000) row3044Sharded_vertex_0016) row3044Sharded_vertex_0032) row3044Sharded_vertex_0048) row3044Sharded_vertex_0064) row3044Sharded_vertex_0080) row3044Sharded_vertex_0096) row3044Sharded_vertex_0112)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row3044Sharded_edge_0000) row3044Sharded_edge_0048) row3044Sharded_edge_0096)
  · exact (joinPacketShard (joinPacketShard (by trivial) row3044Sharded_cell_0000) row3044Sharded_cell_0016)
end Favard.DualRows
