import Favard.DualRowsShard398Positive000
import Favard.DualRowsShard398Positive001
import Favard.DualRowsShard398Vertex000
import Favard.DualRowsShard398Vertex001
import Favard.DualRowsShard398Vertex002
import Favard.DualRowsShard398Vertex003
import Favard.DualRowsShard398Vertex004
import Favard.DualRowsShard398Vertex005
import Favard.DualRowsShard398Edge000
import Favard.DualRowsShard398Edge001
import Favard.DualRowsShard398Cell000
import Favard.DualRowsShard398Cell001

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row398Sharded_checked : Checked row398Sharded := by
  refine checked_packed_vertices_affine_split row398Sharded row398Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (joinBlockShard (by trivial) row398Sharded_positive_0000) row398Sharded_positive_0096)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row398Sharded_vertex_0000) row398Sharded_vertex_0016) row398Sharded_vertex_0032) row398Sharded_vertex_0048) row398Sharded_vertex_0064) row398Sharded_vertex_0080)
  · exact (joinPacketShard (joinPacketShard (by trivial) row398Sharded_edge_0000) row398Sharded_edge_0048)
  · exact (joinPacketShard (joinPacketShard (by trivial) row398Sharded_cell_0000) row398Sharded_cell_0016)
end Favard.DualRows
