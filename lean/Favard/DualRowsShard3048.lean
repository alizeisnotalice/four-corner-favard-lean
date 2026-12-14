import Favard.DualRowsShard3048Positive000
import Favard.DualRowsShard3048Positive001
import Favard.DualRowsShard3048Positive002
import Favard.DualRowsShard3048Vertex000
import Favard.DualRowsShard3048Vertex001
import Favard.DualRowsShard3048Vertex002
import Favard.DualRowsShard3048Vertex003
import Favard.DualRowsShard3048Vertex004
import Favard.DualRowsShard3048Vertex005
import Favard.DualRowsShard3048Vertex006
import Favard.DualRowsShard3048Vertex007
import Favard.DualRowsShard3048Edge000
import Favard.DualRowsShard3048Edge001
import Favard.DualRowsShard3048Edge002
import Favard.DualRowsShard3048Cell000
import Favard.DualRowsShard3048Cell001

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row3048Sharded_checked : Checked row3048Sharded := by
  refine checked_packed_vertices_affine_split row3048Sharded row3048Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (joinBlockShard (joinBlockShard (by trivial) row3048Sharded_positive_0000) row3048Sharded_positive_0096) row3048Sharded_positive_0192)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row3048Sharded_vertex_0000) row3048Sharded_vertex_0016) row3048Sharded_vertex_0032) row3048Sharded_vertex_0048) row3048Sharded_vertex_0064) row3048Sharded_vertex_0080) row3048Sharded_vertex_0096) row3048Sharded_vertex_0112)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row3048Sharded_edge_0000) row3048Sharded_edge_0048) row3048Sharded_edge_0096)
  · exact (joinPacketShard (joinPacketShard (by trivial) row3048Sharded_cell_0000) row3048Sharded_cell_0016)
end Favard.DualRows
