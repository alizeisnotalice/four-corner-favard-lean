import Favard.DualRowsShard3043Positive000
import Favard.DualRowsShard3043Positive001
import Favard.DualRowsShard3043Positive002
import Favard.DualRowsShard3043Vertex000
import Favard.DualRowsShard3043Vertex001
import Favard.DualRowsShard3043Vertex002
import Favard.DualRowsShard3043Vertex003
import Favard.DualRowsShard3043Vertex004
import Favard.DualRowsShard3043Vertex005
import Favard.DualRowsShard3043Vertex006
import Favard.DualRowsShard3043Vertex007
import Favard.DualRowsShard3043Edge000
import Favard.DualRowsShard3043Edge001
import Favard.DualRowsShard3043Edge002
import Favard.DualRowsShard3043Cell000
import Favard.DualRowsShard3043Cell001

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row3043Sharded_checked : Checked row3043Sharded := by
  refine checked_packed_vertices_affine_split row3043Sharded row3043Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (joinBlockShard (joinBlockShard (by trivial) row3043Sharded_positive_0000) row3043Sharded_positive_0096) row3043Sharded_positive_0192)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row3043Sharded_vertex_0000) row3043Sharded_vertex_0016) row3043Sharded_vertex_0032) row3043Sharded_vertex_0048) row3043Sharded_vertex_0064) row3043Sharded_vertex_0080) row3043Sharded_vertex_0096) row3043Sharded_vertex_0112)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row3043Sharded_edge_0000) row3043Sharded_edge_0048) row3043Sharded_edge_0096)
  · exact (joinPacketShard (joinPacketShard (by trivial) row3043Sharded_cell_0000) row3043Sharded_cell_0016)
end Favard.DualRows
