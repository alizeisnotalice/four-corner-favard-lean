import Favard.DualRowsShard3052Positive000
import Favard.DualRowsShard3052Positive001
import Favard.DualRowsShard3052Positive002
import Favard.DualRowsShard3052Vertex000
import Favard.DualRowsShard3052Vertex001
import Favard.DualRowsShard3052Vertex002
import Favard.DualRowsShard3052Vertex003
import Favard.DualRowsShard3052Vertex004
import Favard.DualRowsShard3052Vertex005
import Favard.DualRowsShard3052Vertex006
import Favard.DualRowsShard3052Vertex007
import Favard.DualRowsShard3052Vertex008
import Favard.DualRowsShard3052Edge000
import Favard.DualRowsShard3052Edge001
import Favard.DualRowsShard3052Edge002
import Favard.DualRowsShard3052Cell000
import Favard.DualRowsShard3052Cell001

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row3052Sharded_checked : Checked row3052Sharded := by
  refine checked_packed_vertices_affine_split row3052Sharded row3052Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (joinBlockShard (joinBlockShard (by trivial) row3052Sharded_positive_0000) row3052Sharded_positive_0096) row3052Sharded_positive_0192)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row3052Sharded_vertex_0000) row3052Sharded_vertex_0016) row3052Sharded_vertex_0032) row3052Sharded_vertex_0048) row3052Sharded_vertex_0064) row3052Sharded_vertex_0080) row3052Sharded_vertex_0096) row3052Sharded_vertex_0112) row3052Sharded_vertex_0128)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row3052Sharded_edge_0000) row3052Sharded_edge_0048) row3052Sharded_edge_0096)
  · exact (joinPacketShard (joinPacketShard (by trivial) row3052Sharded_cell_0000) row3052Sharded_cell_0016)
end Favard.DualRows
