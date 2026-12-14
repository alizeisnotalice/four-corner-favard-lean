import Favard.DualRowsShard3000Positive000
import Favard.DualRowsShard3000Positive001
import Favard.DualRowsShard3000Positive002
import Favard.DualRowsShard3000Positive003
import Favard.DualRowsShard3000Vertex000
import Favard.DualRowsShard3000Vertex001
import Favard.DualRowsShard3000Vertex002
import Favard.DualRowsShard3000Vertex003
import Favard.DualRowsShard3000Vertex004
import Favard.DualRowsShard3000Vertex005
import Favard.DualRowsShard3000Vertex006
import Favard.DualRowsShard3000Vertex007
import Favard.DualRowsShard3000Vertex008
import Favard.DualRowsShard3000Vertex009
import Favard.DualRowsShard3000Vertex010
import Favard.DualRowsShard3000Vertex011
import Favard.DualRowsShard3000Vertex012
import Favard.DualRowsShard3000Edge000
import Favard.DualRowsShard3000Edge001
import Favard.DualRowsShard3000Edge002
import Favard.DualRowsShard3000Edge003
import Favard.DualRowsShard3000Cell000
import Favard.DualRowsShard3000Cell001
import Favard.DualRowsShard3000Cell002

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row3000Sharded_checked : Checked row3000Sharded := by
  refine checked_packed_vertices_affine_split row3000Sharded row3000Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (joinBlockShard (joinBlockShard (joinBlockShard (by trivial) row3000Sharded_positive_0000) row3000Sharded_positive_0096) row3000Sharded_positive_0192) row3000Sharded_positive_0288)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row3000Sharded_vertex_0000) row3000Sharded_vertex_0016) row3000Sharded_vertex_0032) row3000Sharded_vertex_0048) row3000Sharded_vertex_0064) row3000Sharded_vertex_0080) row3000Sharded_vertex_0096) row3000Sharded_vertex_0112) row3000Sharded_vertex_0128) row3000Sharded_vertex_0144) row3000Sharded_vertex_0160) row3000Sharded_vertex_0176) row3000Sharded_vertex_0192)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row3000Sharded_edge_0000) row3000Sharded_edge_0048) row3000Sharded_edge_0096) row3000Sharded_edge_0144)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row3000Sharded_cell_0000) row3000Sharded_cell_0016) row3000Sharded_cell_0032)
end Favard.DualRows
