import Favard.DualRowsShard424Positive000
import Favard.DualRowsShard424Positive001
import Favard.DualRowsShard424Positive002
import Favard.DualRowsShard424Positive003
import Favard.DualRowsShard424Vertex000
import Favard.DualRowsShard424Vertex001
import Favard.DualRowsShard424Vertex002
import Favard.DualRowsShard424Vertex003
import Favard.DualRowsShard424Vertex004
import Favard.DualRowsShard424Vertex005
import Favard.DualRowsShard424Edge000
import Favard.DualRowsShard424Edge001
import Favard.DualRowsShard424Edge002
import Favard.DualRowsShard424Edge003
import Favard.DualRowsShard424Cell000
import Favard.DualRowsShard424Cell001

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row424Sharded_checked : Checked row424Sharded := by
  refine checked_packed_vertices_affine_split row424Sharded row424Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (joinBlockShard (joinBlockShard (joinBlockShard (by trivial) row424Sharded_positive_0000) row424Sharded_positive_0096) row424Sharded_positive_0192) row424Sharded_positive_0288)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row424Sharded_vertex_0000) row424Sharded_vertex_0032) row424Sharded_vertex_0064) row424Sharded_vertex_0096) row424Sharded_vertex_0128) row424Sharded_vertex_0160)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row424Sharded_edge_0000) row424Sharded_edge_0048) row424Sharded_edge_0096) row424Sharded_edge_0144)
  · exact (joinPacketShard (joinPacketShard (by trivial) row424Sharded_cell_0000) row424Sharded_cell_0032)
end Favard.DualRows
