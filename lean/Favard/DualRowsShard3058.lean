import Favard.DualRowsShard3058Positive000
import Favard.DualRowsShard3058Positive001
import Favard.DualRowsShard3058Positive002
import Favard.DualRowsShard3058Vertex000
import Favard.DualRowsShard3058Vertex001
import Favard.DualRowsShard3058Vertex002
import Favard.DualRowsShard3058Vertex003
import Favard.DualRowsShard3058Vertex004
import Favard.DualRowsShard3058Vertex005
import Favard.DualRowsShard3058Vertex006
import Favard.DualRowsShard3058Vertex007
import Favard.DualRowsShard3058Vertex008
import Favard.DualRowsShard3058Vertex009
import Favard.DualRowsShard3058Edge000
import Favard.DualRowsShard3058Edge001
import Favard.DualRowsShard3058Edge002
import Favard.DualRowsShard3058Cell000
import Favard.DualRowsShard3058Cell001
import Favard.DualRowsShard3058Cell002

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row3058Sharded_checked : Checked row3058Sharded := by
  refine checked_packed_vertices_affine_split row3058Sharded row3058Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (joinBlockShard (joinBlockShard (by trivial) row3058Sharded_positive_0000) row3058Sharded_positive_0096) row3058Sharded_positive_0192)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row3058Sharded_vertex_0000) row3058Sharded_vertex_0016) row3058Sharded_vertex_0032) row3058Sharded_vertex_0048) row3058Sharded_vertex_0064) row3058Sharded_vertex_0080) row3058Sharded_vertex_0096) row3058Sharded_vertex_0112) row3058Sharded_vertex_0128) row3058Sharded_vertex_0144)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row3058Sharded_edge_0000) row3058Sharded_edge_0048) row3058Sharded_edge_0096)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row3058Sharded_cell_0000) row3058Sharded_cell_0016) row3058Sharded_cell_0032)
end Favard.DualRows
