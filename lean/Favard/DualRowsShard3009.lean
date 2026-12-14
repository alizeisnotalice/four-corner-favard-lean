import Favard.DualRowsShard3009Positive000
import Favard.DualRowsShard3009Positive001
import Favard.DualRowsShard3009Positive002
import Favard.DualRowsShard3009Positive003
import Favard.DualRowsShard3009Vertex000
import Favard.DualRowsShard3009Vertex001
import Favard.DualRowsShard3009Vertex002
import Favard.DualRowsShard3009Vertex003
import Favard.DualRowsShard3009Vertex004
import Favard.DualRowsShard3009Vertex005
import Favard.DualRowsShard3009Vertex006
import Favard.DualRowsShard3009Vertex007
import Favard.DualRowsShard3009Vertex008
import Favard.DualRowsShard3009Vertex009
import Favard.DualRowsShard3009Vertex010
import Favard.DualRowsShard3009Vertex011
import Favard.DualRowsShard3009Vertex012
import Favard.DualRowsShard3009Edge000
import Favard.DualRowsShard3009Edge001
import Favard.DualRowsShard3009Edge002
import Favard.DualRowsShard3009Edge003
import Favard.DualRowsShard3009Cell000
import Favard.DualRowsShard3009Cell001
import Favard.DualRowsShard3009Cell002

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row3009Sharded_checked : Checked row3009Sharded := by
  refine checked_packed_vertices_affine_split row3009Sharded row3009Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (joinBlockShard (joinBlockShard (joinBlockShard (by trivial) row3009Sharded_positive_0000) row3009Sharded_positive_0096) row3009Sharded_positive_0192) row3009Sharded_positive_0288)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row3009Sharded_vertex_0000) row3009Sharded_vertex_0016) row3009Sharded_vertex_0032) row3009Sharded_vertex_0048) row3009Sharded_vertex_0064) row3009Sharded_vertex_0080) row3009Sharded_vertex_0096) row3009Sharded_vertex_0112) row3009Sharded_vertex_0128) row3009Sharded_vertex_0144) row3009Sharded_vertex_0160) row3009Sharded_vertex_0176) row3009Sharded_vertex_0192)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row3009Sharded_edge_0000) row3009Sharded_edge_0048) row3009Sharded_edge_0096) row3009Sharded_edge_0144)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row3009Sharded_cell_0000) row3009Sharded_cell_0016) row3009Sharded_cell_0032)
end Favard.DualRows
