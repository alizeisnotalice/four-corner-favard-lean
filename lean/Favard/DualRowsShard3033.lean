import Favard.DualRowsShard3033Positive000
import Favard.DualRowsShard3033Positive001
import Favard.DualRowsShard3033Vertex000
import Favard.DualRowsShard3033Vertex001
import Favard.DualRowsShard3033Vertex002
import Favard.DualRowsShard3033Vertex003
import Favard.DualRowsShard3033Vertex004
import Favard.DualRowsShard3033Vertex005
import Favard.DualRowsShard3033Edge000
import Favard.DualRowsShard3033Edge001
import Favard.DualRowsShard3033Cell000
import Favard.DualRowsShard3033Cell001

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row3033Sharded_checked : Checked row3033Sharded := by
  refine checked_packed_vertices_affine_split row3033Sharded row3033Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (joinBlockShard (by trivial) row3033Sharded_positive_0000) row3033Sharded_positive_0096)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row3033Sharded_vertex_0000) row3033Sharded_vertex_0016) row3033Sharded_vertex_0032) row3033Sharded_vertex_0048) row3033Sharded_vertex_0064) row3033Sharded_vertex_0080)
  · exact (joinPacketShard (joinPacketShard (by trivial) row3033Sharded_edge_0000) row3033Sharded_edge_0048)
  · exact (joinPacketShard (joinPacketShard (by trivial) row3033Sharded_cell_0000) row3033Sharded_cell_0016)
end Favard.DualRows
