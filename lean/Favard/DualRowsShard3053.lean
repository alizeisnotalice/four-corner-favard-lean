import Favard.DualRowsShard3053Positive000
import Favard.DualRowsShard3053Positive001
import Favard.DualRowsShard3053Positive002
import Favard.DualRowsShard3053Vertex000
import Favard.DualRowsShard3053Vertex001
import Favard.DualRowsShard3053Vertex002
import Favard.DualRowsShard3053Vertex003
import Favard.DualRowsShard3053Vertex004
import Favard.DualRowsShard3053Vertex005
import Favard.DualRowsShard3053Vertex006
import Favard.DualRowsShard3053Vertex007
import Favard.DualRowsShard3053Vertex008
import Favard.DualRowsShard3053Edge000
import Favard.DualRowsShard3053Edge001
import Favard.DualRowsShard3053Edge002
import Favard.DualRowsShard3053Cell000
import Favard.DualRowsShard3053Cell001

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row3053Sharded_checked : Checked row3053Sharded := by
  refine checked_packed_vertices_affine_split row3053Sharded row3053Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (joinBlockShard (joinBlockShard (by trivial) row3053Sharded_positive_0000) row3053Sharded_positive_0096) row3053Sharded_positive_0192)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row3053Sharded_vertex_0000) row3053Sharded_vertex_0016) row3053Sharded_vertex_0032) row3053Sharded_vertex_0048) row3053Sharded_vertex_0064) row3053Sharded_vertex_0080) row3053Sharded_vertex_0096) row3053Sharded_vertex_0112) row3053Sharded_vertex_0128)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row3053Sharded_edge_0000) row3053Sharded_edge_0048) row3053Sharded_edge_0096)
  · exact (joinPacketShard (joinPacketShard (by trivial) row3053Sharded_cell_0000) row3053Sharded_cell_0016)
end Favard.DualRows
