import Favard.DualRowsShard3035Positive000
import Favard.DualRowsShard3035Positive001
import Favard.DualRowsShard3035Vertex000
import Favard.DualRowsShard3035Vertex001
import Favard.DualRowsShard3035Vertex002
import Favard.DualRowsShard3035Vertex003
import Favard.DualRowsShard3035Vertex004
import Favard.DualRowsShard3035Vertex005
import Favard.DualRowsShard3035Edge000
import Favard.DualRowsShard3035Edge001
import Favard.DualRowsShard3035Cell000
import Favard.DualRowsShard3035Cell001

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row3035Sharded_checked : Checked row3035Sharded := by
  refine checked_packed_vertices_affine_split row3035Sharded row3035Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (joinBlockShard (by trivial) row3035Sharded_positive_0000) row3035Sharded_positive_0096)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row3035Sharded_vertex_0000) row3035Sharded_vertex_0016) row3035Sharded_vertex_0032) row3035Sharded_vertex_0048) row3035Sharded_vertex_0064) row3035Sharded_vertex_0080)
  · exact (joinPacketShard (joinPacketShard (by trivial) row3035Sharded_edge_0000) row3035Sharded_edge_0048)
  · exact (joinPacketShard (joinPacketShard (by trivial) row3035Sharded_cell_0000) row3035Sharded_cell_0016)
end Favard.DualRows
