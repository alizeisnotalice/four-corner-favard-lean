import Favard.DualRowsShard3025Positive000
import Favard.DualRowsShard3025Positive001
import Favard.DualRowsShard3025Vertex000
import Favard.DualRowsShard3025Vertex001
import Favard.DualRowsShard3025Vertex002
import Favard.DualRowsShard3025Vertex003
import Favard.DualRowsShard3025Edge000
import Favard.DualRowsShard3025Edge001
import Favard.DualRowsShard3025Cell000

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row3025Sharded_checked : Checked row3025Sharded := by
  refine checked_packed_vertices_affine_split row3025Sharded row3025Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (joinBlockShard (by trivial) row3025Sharded_positive_0000) row3025Sharded_positive_0096)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row3025Sharded_vertex_0000) row3025Sharded_vertex_0016) row3025Sharded_vertex_0032) row3025Sharded_vertex_0048)
  · exact (joinPacketShard (joinPacketShard (by trivial) row3025Sharded_edge_0000) row3025Sharded_edge_0048)
  · exact (joinPacketShard (by trivial) row3025Sharded_cell_0000)
end Favard.DualRows
