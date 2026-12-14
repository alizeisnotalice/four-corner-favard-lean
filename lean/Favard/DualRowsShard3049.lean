import Favard.DualRowsShard3049Positive000
import Favard.DualRowsShard3049Positive001
import Favard.DualRowsShard3049Positive002
import Favard.DualRowsShard3049Vertex000
import Favard.DualRowsShard3049Vertex001
import Favard.DualRowsShard3049Vertex002
import Favard.DualRowsShard3049Vertex003
import Favard.DualRowsShard3049Vertex004
import Favard.DualRowsShard3049Vertex005
import Favard.DualRowsShard3049Vertex006
import Favard.DualRowsShard3049Vertex007
import Favard.DualRowsShard3049Edge000
import Favard.DualRowsShard3049Edge001
import Favard.DualRowsShard3049Edge002
import Favard.DualRowsShard3049Cell000
import Favard.DualRowsShard3049Cell001

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row3049Sharded_checked : Checked row3049Sharded := by
  refine checked_packed_vertices_affine_split row3049Sharded row3049Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (joinBlockShard (joinBlockShard (by trivial) row3049Sharded_positive_0000) row3049Sharded_positive_0096) row3049Sharded_positive_0192)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row3049Sharded_vertex_0000) row3049Sharded_vertex_0016) row3049Sharded_vertex_0032) row3049Sharded_vertex_0048) row3049Sharded_vertex_0064) row3049Sharded_vertex_0080) row3049Sharded_vertex_0096) row3049Sharded_vertex_0112)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row3049Sharded_edge_0000) row3049Sharded_edge_0048) row3049Sharded_edge_0096)
  · exact (joinPacketShard (joinPacketShard (by trivial) row3049Sharded_cell_0000) row3049Sharded_cell_0016)
end Favard.DualRows
