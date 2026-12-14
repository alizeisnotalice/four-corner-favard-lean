import Favard.DualRowsShard3036Positive000
import Favard.DualRowsShard3036Positive001
import Favard.DualRowsShard3036Vertex000
import Favard.DualRowsShard3036Vertex001
import Favard.DualRowsShard3036Vertex002
import Favard.DualRowsShard3036Vertex003
import Favard.DualRowsShard3036Vertex004
import Favard.DualRowsShard3036Vertex005
import Favard.DualRowsShard3036Edge000
import Favard.DualRowsShard3036Edge001
import Favard.DualRowsShard3036Cell000
import Favard.DualRowsShard3036Cell001

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row3036Sharded_checked : Checked row3036Sharded := by
  refine checked_packed_vertices_affine_split row3036Sharded row3036Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (joinBlockShard (by trivial) row3036Sharded_positive_0000) row3036Sharded_positive_0096)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row3036Sharded_vertex_0000) row3036Sharded_vertex_0016) row3036Sharded_vertex_0032) row3036Sharded_vertex_0048) row3036Sharded_vertex_0064) row3036Sharded_vertex_0080)
  · exact (joinPacketShard (joinPacketShard (by trivial) row3036Sharded_edge_0000) row3036Sharded_edge_0048)
  · exact (joinPacketShard (joinPacketShard (by trivial) row3036Sharded_cell_0000) row3036Sharded_cell_0016)
end Favard.DualRows
