import Favard.DualRowsShard3024Positive000
import Favard.DualRowsShard3024Positive001
import Favard.DualRowsShard3024Vertex000
import Favard.DualRowsShard3024Vertex001
import Favard.DualRowsShard3024Vertex002
import Favard.DualRowsShard3024Vertex003
import Favard.DualRowsShard3024Edge000
import Favard.DualRowsShard3024Edge001
import Favard.DualRowsShard3024Cell000

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row3024Sharded_checked : Checked row3024Sharded := by
  refine checked_packed_vertices_affine_split row3024Sharded row3024Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (joinBlockShard (by trivial) row3024Sharded_positive_0000) row3024Sharded_positive_0096)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row3024Sharded_vertex_0000) row3024Sharded_vertex_0016) row3024Sharded_vertex_0032) row3024Sharded_vertex_0048)
  · exact (joinPacketShard (joinPacketShard (by trivial) row3024Sharded_edge_0000) row3024Sharded_edge_0048)
  · exact (joinPacketShard (by trivial) row3024Sharded_cell_0000)
end Favard.DualRows
