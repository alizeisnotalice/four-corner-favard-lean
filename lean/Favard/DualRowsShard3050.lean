import Favard.DualRowsShard3050Positive000
import Favard.DualRowsShard3050Positive001
import Favard.DualRowsShard3050Positive002
import Favard.DualRowsShard3050Vertex000
import Favard.DualRowsShard3050Vertex001
import Favard.DualRowsShard3050Vertex002
import Favard.DualRowsShard3050Vertex003
import Favard.DualRowsShard3050Vertex004
import Favard.DualRowsShard3050Vertex005
import Favard.DualRowsShard3050Vertex006
import Favard.DualRowsShard3050Vertex007
import Favard.DualRowsShard3050Edge000
import Favard.DualRowsShard3050Edge001
import Favard.DualRowsShard3050Edge002
import Favard.DualRowsShard3050Cell000
import Favard.DualRowsShard3050Cell001

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row3050Sharded_checked : Checked row3050Sharded := by
  refine checked_packed_vertices_affine_split row3050Sharded row3050Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (joinBlockShard (joinBlockShard (by trivial) row3050Sharded_positive_0000) row3050Sharded_positive_0096) row3050Sharded_positive_0192)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row3050Sharded_vertex_0000) row3050Sharded_vertex_0016) row3050Sharded_vertex_0032) row3050Sharded_vertex_0048) row3050Sharded_vertex_0064) row3050Sharded_vertex_0080) row3050Sharded_vertex_0096) row3050Sharded_vertex_0112)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row3050Sharded_edge_0000) row3050Sharded_edge_0048) row3050Sharded_edge_0096)
  · exact (joinPacketShard (joinPacketShard (by trivial) row3050Sharded_cell_0000) row3050Sharded_cell_0016)
end Favard.DualRows
