import Favard.DualRowsShard3047Positive000
import Favard.DualRowsShard3047Positive001
import Favard.DualRowsShard3047Positive002
import Favard.DualRowsShard3047Vertex000
import Favard.DualRowsShard3047Vertex001
import Favard.DualRowsShard3047Vertex002
import Favard.DualRowsShard3047Vertex003
import Favard.DualRowsShard3047Vertex004
import Favard.DualRowsShard3047Vertex005
import Favard.DualRowsShard3047Vertex006
import Favard.DualRowsShard3047Vertex007
import Favard.DualRowsShard3047Edge000
import Favard.DualRowsShard3047Edge001
import Favard.DualRowsShard3047Edge002
import Favard.DualRowsShard3047Cell000
import Favard.DualRowsShard3047Cell001

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row3047Sharded_checked : Checked row3047Sharded := by
  refine checked_packed_vertices_affine_split row3047Sharded row3047Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (joinBlockShard (joinBlockShard (by trivial) row3047Sharded_positive_0000) row3047Sharded_positive_0096) row3047Sharded_positive_0192)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row3047Sharded_vertex_0000) row3047Sharded_vertex_0016) row3047Sharded_vertex_0032) row3047Sharded_vertex_0048) row3047Sharded_vertex_0064) row3047Sharded_vertex_0080) row3047Sharded_vertex_0096) row3047Sharded_vertex_0112)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row3047Sharded_edge_0000) row3047Sharded_edge_0048) row3047Sharded_edge_0096)
  · exact (joinPacketShard (joinPacketShard (by trivial) row3047Sharded_cell_0000) row3047Sharded_cell_0016)
end Favard.DualRows
