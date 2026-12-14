import Favard.DualRowsShard3046Positive000
import Favard.DualRowsShard3046Positive001
import Favard.DualRowsShard3046Positive002
import Favard.DualRowsShard3046Vertex000
import Favard.DualRowsShard3046Vertex001
import Favard.DualRowsShard3046Vertex002
import Favard.DualRowsShard3046Vertex003
import Favard.DualRowsShard3046Vertex004
import Favard.DualRowsShard3046Vertex005
import Favard.DualRowsShard3046Vertex006
import Favard.DualRowsShard3046Vertex007
import Favard.DualRowsShard3046Edge000
import Favard.DualRowsShard3046Edge001
import Favard.DualRowsShard3046Edge002
import Favard.DualRowsShard3046Cell000
import Favard.DualRowsShard3046Cell001

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row3046Sharded_checked : Checked row3046Sharded := by
  refine checked_packed_vertices_affine_split row3046Sharded row3046Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (joinBlockShard (joinBlockShard (by trivial) row3046Sharded_positive_0000) row3046Sharded_positive_0096) row3046Sharded_positive_0192)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row3046Sharded_vertex_0000) row3046Sharded_vertex_0016) row3046Sharded_vertex_0032) row3046Sharded_vertex_0048) row3046Sharded_vertex_0064) row3046Sharded_vertex_0080) row3046Sharded_vertex_0096) row3046Sharded_vertex_0112)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row3046Sharded_edge_0000) row3046Sharded_edge_0048) row3046Sharded_edge_0096)
  · exact (joinPacketShard (joinPacketShard (by trivial) row3046Sharded_cell_0000) row3046Sharded_cell_0016)
end Favard.DualRows
