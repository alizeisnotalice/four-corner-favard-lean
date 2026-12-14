import Favard.DualRowsShard3032Positive000
import Favard.DualRowsShard3032Positive001
import Favard.DualRowsShard3032Vertex000
import Favard.DualRowsShard3032Vertex001
import Favard.DualRowsShard3032Vertex002
import Favard.DualRowsShard3032Vertex003
import Favard.DualRowsShard3032Vertex004
import Favard.DualRowsShard3032Vertex005
import Favard.DualRowsShard3032Edge000
import Favard.DualRowsShard3032Edge001
import Favard.DualRowsShard3032Cell000
import Favard.DualRowsShard3032Cell001

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row3032Sharded_checked : Checked row3032Sharded := by
  refine checked_packed_vertices_affine_split row3032Sharded row3032Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (joinBlockShard (by trivial) row3032Sharded_positive_0000) row3032Sharded_positive_0096)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row3032Sharded_vertex_0000) row3032Sharded_vertex_0016) row3032Sharded_vertex_0032) row3032Sharded_vertex_0048) row3032Sharded_vertex_0064) row3032Sharded_vertex_0080)
  · exact (joinPacketShard (joinPacketShard (by trivial) row3032Sharded_edge_0000) row3032Sharded_edge_0048)
  · exact (joinPacketShard (joinPacketShard (by trivial) row3032Sharded_cell_0000) row3032Sharded_cell_0016)
end Favard.DualRows
