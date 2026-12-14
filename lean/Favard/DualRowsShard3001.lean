import Favard.DualRowsShard3001Positive000
import Favard.DualRowsShard3001Positive001
import Favard.DualRowsShard3001Positive002
import Favard.DualRowsShard3001Positive003
import Favard.DualRowsShard3001Vertex000
import Favard.DualRowsShard3001Vertex001
import Favard.DualRowsShard3001Vertex002
import Favard.DualRowsShard3001Vertex003
import Favard.DualRowsShard3001Vertex004
import Favard.DualRowsShard3001Vertex005
import Favard.DualRowsShard3001Vertex006
import Favard.DualRowsShard3001Vertex007
import Favard.DualRowsShard3001Vertex008
import Favard.DualRowsShard3001Vertex009
import Favard.DualRowsShard3001Vertex010
import Favard.DualRowsShard3001Vertex011
import Favard.DualRowsShard3001Vertex012
import Favard.DualRowsShard3001Edge000
import Favard.DualRowsShard3001Edge001
import Favard.DualRowsShard3001Edge002
import Favard.DualRowsShard3001Edge003
import Favard.DualRowsShard3001Cell000
import Favard.DualRowsShard3001Cell001
import Favard.DualRowsShard3001Cell002

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row3001Sharded_checked : Checked row3001Sharded := by
  refine checked_packed_vertices_affine_split row3001Sharded row3001Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (joinBlockShard (joinBlockShard (joinBlockShard (by trivial) row3001Sharded_positive_0000) row3001Sharded_positive_0096) row3001Sharded_positive_0192) row3001Sharded_positive_0288)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row3001Sharded_vertex_0000) row3001Sharded_vertex_0016) row3001Sharded_vertex_0032) row3001Sharded_vertex_0048) row3001Sharded_vertex_0064) row3001Sharded_vertex_0080) row3001Sharded_vertex_0096) row3001Sharded_vertex_0112) row3001Sharded_vertex_0128) row3001Sharded_vertex_0144) row3001Sharded_vertex_0160) row3001Sharded_vertex_0176) row3001Sharded_vertex_0192)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row3001Sharded_edge_0000) row3001Sharded_edge_0048) row3001Sharded_edge_0096) row3001Sharded_edge_0144)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row3001Sharded_cell_0000) row3001Sharded_cell_0016) row3001Sharded_cell_0032)
end Favard.DualRows
