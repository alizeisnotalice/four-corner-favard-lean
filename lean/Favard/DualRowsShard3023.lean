import Favard.DualRowsShard3023Positive000
import Favard.DualRowsShard3023Positive001
import Favard.DualRowsShard3023Vertex000
import Favard.DualRowsShard3023Vertex001
import Favard.DualRowsShard3023Vertex002
import Favard.DualRowsShard3023Vertex003
import Favard.DualRowsShard3023Edge000
import Favard.DualRowsShard3023Edge001
import Favard.DualRowsShard3023Cell000

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row3023Sharded_checked : Checked row3023Sharded := by
  refine checked_packed_vertices_affine_split row3023Sharded row3023Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (joinBlockShard (by trivial) row3023Sharded_positive_0000) row3023Sharded_positive_0096)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row3023Sharded_vertex_0000) row3023Sharded_vertex_0016) row3023Sharded_vertex_0032) row3023Sharded_vertex_0048)
  · exact (joinPacketShard (joinPacketShard (by trivial) row3023Sharded_edge_0000) row3023Sharded_edge_0048)
  · exact (joinPacketShard (by trivial) row3023Sharded_cell_0000)
end Favard.DualRows
