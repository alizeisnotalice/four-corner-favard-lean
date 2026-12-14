import Favard.DualRowsShard3020Positive000
import Favard.DualRowsShard3020Positive001
import Favard.DualRowsShard3020Vertex000
import Favard.DualRowsShard3020Vertex001
import Favard.DualRowsShard3020Vertex002
import Favard.DualRowsShard3020Vertex003
import Favard.DualRowsShard3020Edge000
import Favard.DualRowsShard3020Edge001
import Favard.DualRowsShard3020Cell000

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row3020Sharded_checked : Checked row3020Sharded := by
  refine checked_packed_vertices_affine_split row3020Sharded row3020Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (joinBlockShard (by trivial) row3020Sharded_positive_0000) row3020Sharded_positive_0096)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row3020Sharded_vertex_0000) row3020Sharded_vertex_0016) row3020Sharded_vertex_0032) row3020Sharded_vertex_0048)
  · exact (joinPacketShard (joinPacketShard (by trivial) row3020Sharded_edge_0000) row3020Sharded_edge_0048)
  · exact (joinPacketShard (by trivial) row3020Sharded_cell_0000)
end Favard.DualRows
