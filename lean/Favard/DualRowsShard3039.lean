import Favard.DualRowsShard3039Positive000
import Favard.DualRowsShard3039Positive001
import Favard.DualRowsShard3039Positive002
import Favard.DualRowsShard3039Vertex000
import Favard.DualRowsShard3039Vertex001
import Favard.DualRowsShard3039Vertex002
import Favard.DualRowsShard3039Vertex003
import Favard.DualRowsShard3039Vertex004
import Favard.DualRowsShard3039Vertex005
import Favard.DualRowsShard3039Vertex006
import Favard.DualRowsShard3039Edge000
import Favard.DualRowsShard3039Edge001
import Favard.DualRowsShard3039Edge002
import Favard.DualRowsShard3039Cell000
import Favard.DualRowsShard3039Cell001

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row3039Sharded_checked : Checked row3039Sharded := by
  refine checked_packed_vertices_affine_split row3039Sharded row3039Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (joinBlockShard (joinBlockShard (by trivial) row3039Sharded_positive_0000) row3039Sharded_positive_0096) row3039Sharded_positive_0192)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row3039Sharded_vertex_0000) row3039Sharded_vertex_0016) row3039Sharded_vertex_0032) row3039Sharded_vertex_0048) row3039Sharded_vertex_0064) row3039Sharded_vertex_0080) row3039Sharded_vertex_0096)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row3039Sharded_edge_0000) row3039Sharded_edge_0048) row3039Sharded_edge_0096)
  · exact (joinPacketShard (joinPacketShard (by trivial) row3039Sharded_cell_0000) row3039Sharded_cell_0016)
end Favard.DualRows
