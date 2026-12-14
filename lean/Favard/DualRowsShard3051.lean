import Favard.DualRowsShard3051Positive000
import Favard.DualRowsShard3051Positive001
import Favard.DualRowsShard3051Positive002
import Favard.DualRowsShard3051Vertex000
import Favard.DualRowsShard3051Vertex001
import Favard.DualRowsShard3051Vertex002
import Favard.DualRowsShard3051Vertex003
import Favard.DualRowsShard3051Vertex004
import Favard.DualRowsShard3051Vertex005
import Favard.DualRowsShard3051Vertex006
import Favard.DualRowsShard3051Vertex007
import Favard.DualRowsShard3051Vertex008
import Favard.DualRowsShard3051Edge000
import Favard.DualRowsShard3051Edge001
import Favard.DualRowsShard3051Edge002
import Favard.DualRowsShard3051Cell000
import Favard.DualRowsShard3051Cell001

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row3051Sharded_checked : Checked row3051Sharded := by
  refine checked_packed_vertices_affine_split row3051Sharded row3051Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (joinBlockShard (joinBlockShard (by trivial) row3051Sharded_positive_0000) row3051Sharded_positive_0096) row3051Sharded_positive_0192)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row3051Sharded_vertex_0000) row3051Sharded_vertex_0016) row3051Sharded_vertex_0032) row3051Sharded_vertex_0048) row3051Sharded_vertex_0064) row3051Sharded_vertex_0080) row3051Sharded_vertex_0096) row3051Sharded_vertex_0112) row3051Sharded_vertex_0128)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row3051Sharded_edge_0000) row3051Sharded_edge_0048) row3051Sharded_edge_0096)
  · exact (joinPacketShard (joinPacketShard (by trivial) row3051Sharded_cell_0000) row3051Sharded_cell_0016)
end Favard.DualRows
