import Favard.DualRowsShard3045Positive000
import Favard.DualRowsShard3045Positive001
import Favard.DualRowsShard3045Positive002
import Favard.DualRowsShard3045Vertex000
import Favard.DualRowsShard3045Vertex001
import Favard.DualRowsShard3045Vertex002
import Favard.DualRowsShard3045Vertex003
import Favard.DualRowsShard3045Vertex004
import Favard.DualRowsShard3045Vertex005
import Favard.DualRowsShard3045Vertex006
import Favard.DualRowsShard3045Vertex007
import Favard.DualRowsShard3045Edge000
import Favard.DualRowsShard3045Edge001
import Favard.DualRowsShard3045Edge002
import Favard.DualRowsShard3045Cell000
import Favard.DualRowsShard3045Cell001

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row3045Sharded_checked : Checked row3045Sharded := by
  refine checked_packed_vertices_affine_split row3045Sharded row3045Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (joinBlockShard (joinBlockShard (by trivial) row3045Sharded_positive_0000) row3045Sharded_positive_0096) row3045Sharded_positive_0192)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row3045Sharded_vertex_0000) row3045Sharded_vertex_0016) row3045Sharded_vertex_0032) row3045Sharded_vertex_0048) row3045Sharded_vertex_0064) row3045Sharded_vertex_0080) row3045Sharded_vertex_0096) row3045Sharded_vertex_0112)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row3045Sharded_edge_0000) row3045Sharded_edge_0048) row3045Sharded_edge_0096)
  · exact (joinPacketShard (joinPacketShard (by trivial) row3045Sharded_cell_0000) row3045Sharded_cell_0016)
end Favard.DualRows
