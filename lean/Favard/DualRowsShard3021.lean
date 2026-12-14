import Favard.DualRowsShard3021Positive000
import Favard.DualRowsShard3021Positive001
import Favard.DualRowsShard3021Vertex000
import Favard.DualRowsShard3021Vertex001
import Favard.DualRowsShard3021Vertex002
import Favard.DualRowsShard3021Vertex003
import Favard.DualRowsShard3021Edge000
import Favard.DualRowsShard3021Edge001
import Favard.DualRowsShard3021Cell000

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row3021Sharded_checked : Checked row3021Sharded := by
  refine checked_packed_vertices_affine_split row3021Sharded row3021Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (joinBlockShard (by trivial) row3021Sharded_positive_0000) row3021Sharded_positive_0096)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row3021Sharded_vertex_0000) row3021Sharded_vertex_0016) row3021Sharded_vertex_0032) row3021Sharded_vertex_0048)
  · exact (joinPacketShard (joinPacketShard (by trivial) row3021Sharded_edge_0000) row3021Sharded_edge_0048)
  · exact (joinPacketShard (by trivial) row3021Sharded_cell_0000)
end Favard.DualRows
