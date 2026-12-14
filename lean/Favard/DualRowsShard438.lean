import Favard.DualRowsShard438Positive000
import Favard.DualRowsShard438Positive001
import Favard.DualRowsShard438Positive002
import Favard.DualRowsShard438Positive003
import Favard.DualRowsShard438Vertex000
import Favard.DualRowsShard438Vertex001
import Favard.DualRowsShard438Vertex002
import Favard.DualRowsShard438Vertex003
import Favard.DualRowsShard438Vertex004
import Favard.DualRowsShard438Vertex005
import Favard.DualRowsShard438Vertex006
import Favard.DualRowsShard438Vertex007
import Favard.DualRowsShard438Vertex008
import Favard.DualRowsShard438Vertex009
import Favard.DualRowsShard438Vertex010
import Favard.DualRowsShard438Vertex011
import Favard.DualRowsShard438Edge000
import Favard.DualRowsShard438Edge001
import Favard.DualRowsShard438Edge002
import Favard.DualRowsShard438Edge003
import Favard.DualRowsShard438Cell000
import Favard.DualRowsShard438Cell001
import Favard.DualRowsShard438Cell002

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row438Sharded_checked : Checked row438Sharded := by
  refine checked_packed_vertices_affine_split row438Sharded row438Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (joinBlockShard (joinBlockShard (joinBlockShard (by trivial) row438Sharded_positive_0000) row438Sharded_positive_0096) row438Sharded_positive_0192) row438Sharded_positive_0288)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row438Sharded_vertex_0000) row438Sharded_vertex_0016) row438Sharded_vertex_0032) row438Sharded_vertex_0048) row438Sharded_vertex_0064) row438Sharded_vertex_0080) row438Sharded_vertex_0096) row438Sharded_vertex_0112) row438Sharded_vertex_0128) row438Sharded_vertex_0144) row438Sharded_vertex_0160) row438Sharded_vertex_0176)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row438Sharded_edge_0000) row438Sharded_edge_0048) row438Sharded_edge_0096) row438Sharded_edge_0144)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row438Sharded_cell_0000) row438Sharded_cell_0016) row438Sharded_cell_0032)
end Favard.DualRows
