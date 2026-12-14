import Favard.DualRowsShard3026Positive000
import Favard.DualRowsShard3026Positive001
import Favard.DualRowsShard3026Vertex000
import Favard.DualRowsShard3026Vertex001
import Favard.DualRowsShard3026Vertex002
import Favard.DualRowsShard3026Vertex003
import Favard.DualRowsShard3026Vertex004
import Favard.DualRowsShard3026Edge000
import Favard.DualRowsShard3026Edge001
import Favard.DualRowsShard3026Cell000
import Favard.DualRowsShard3026Cell001

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row3026Sharded_checked : Checked row3026Sharded := by
  refine checked_packed_vertices_affine_split row3026Sharded row3026Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (joinBlockShard (by trivial) row3026Sharded_positive_0000) row3026Sharded_positive_0096)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row3026Sharded_vertex_0000) row3026Sharded_vertex_0016) row3026Sharded_vertex_0032) row3026Sharded_vertex_0048) row3026Sharded_vertex_0064)
  · exact (joinPacketShard (joinPacketShard (by trivial) row3026Sharded_edge_0000) row3026Sharded_edge_0048)
  · exact (joinPacketShard (joinPacketShard (by trivial) row3026Sharded_cell_0000) row3026Sharded_cell_0016)
end Favard.DualRows
