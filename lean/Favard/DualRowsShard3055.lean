import Favard.DualRowsShard3055Positive000
import Favard.DualRowsShard3055Positive001
import Favard.DualRowsShard3055Positive002
import Favard.DualRowsShard3055Vertex000
import Favard.DualRowsShard3055Vertex001
import Favard.DualRowsShard3055Vertex002
import Favard.DualRowsShard3055Vertex003
import Favard.DualRowsShard3055Vertex004
import Favard.DualRowsShard3055Vertex005
import Favard.DualRowsShard3055Vertex006
import Favard.DualRowsShard3055Vertex007
import Favard.DualRowsShard3055Vertex008
import Favard.DualRowsShard3055Vertex009
import Favard.DualRowsShard3055Edge000
import Favard.DualRowsShard3055Edge001
import Favard.DualRowsShard3055Edge002
import Favard.DualRowsShard3055Cell000
import Favard.DualRowsShard3055Cell001
import Favard.DualRowsShard3055Cell002

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row3055Sharded_checked : Checked row3055Sharded := by
  refine checked_packed_vertices_affine_split row3055Sharded row3055Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (joinBlockShard (joinBlockShard (by trivial) row3055Sharded_positive_0000) row3055Sharded_positive_0096) row3055Sharded_positive_0192)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row3055Sharded_vertex_0000) row3055Sharded_vertex_0016) row3055Sharded_vertex_0032) row3055Sharded_vertex_0048) row3055Sharded_vertex_0064) row3055Sharded_vertex_0080) row3055Sharded_vertex_0096) row3055Sharded_vertex_0112) row3055Sharded_vertex_0128) row3055Sharded_vertex_0144)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row3055Sharded_edge_0000) row3055Sharded_edge_0048) row3055Sharded_edge_0096)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row3055Sharded_cell_0000) row3055Sharded_cell_0016) row3055Sharded_cell_0032)
end Favard.DualRows
