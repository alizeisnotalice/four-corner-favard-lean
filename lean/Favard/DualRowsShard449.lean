import Favard.DualRowsShard449Positive000
import Favard.DualRowsShard449Positive001
import Favard.DualRowsShard449Positive002
import Favard.DualRowsShard449Positive003
import Favard.DualRowsShard449Vertex000
import Favard.DualRowsShard449Vertex001
import Favard.DualRowsShard449Vertex002
import Favard.DualRowsShard449Vertex003
import Favard.DualRowsShard449Vertex004
import Favard.DualRowsShard449Vertex005
import Favard.DualRowsShard449Vertex006
import Favard.DualRowsShard449Vertex007
import Favard.DualRowsShard449Vertex008
import Favard.DualRowsShard449Vertex009
import Favard.DualRowsShard449Vertex010
import Favard.DualRowsShard449Vertex011
import Favard.DualRowsShard449Edge000
import Favard.DualRowsShard449Edge001
import Favard.DualRowsShard449Edge002
import Favard.DualRowsShard449Edge003
import Favard.DualRowsShard449Cell000
import Favard.DualRowsShard449Cell001
import Favard.DualRowsShard449Cell002

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row449Sharded_checked : Checked row449Sharded := by
  refine checked_packed_vertices_affine_split row449Sharded row449Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (joinBlockShard (joinBlockShard (joinBlockShard (by trivial) row449Sharded_positive_0000) row449Sharded_positive_0096) row449Sharded_positive_0192) row449Sharded_positive_0288)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row449Sharded_vertex_0000) row449Sharded_vertex_0016) row449Sharded_vertex_0032) row449Sharded_vertex_0048) row449Sharded_vertex_0064) row449Sharded_vertex_0080) row449Sharded_vertex_0096) row449Sharded_vertex_0112) row449Sharded_vertex_0128) row449Sharded_vertex_0144) row449Sharded_vertex_0160) row449Sharded_vertex_0176)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row449Sharded_edge_0000) row449Sharded_edge_0048) row449Sharded_edge_0096) row449Sharded_edge_0144)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row449Sharded_cell_0000) row449Sharded_cell_0016) row449Sharded_cell_0032)
end Favard.DualRows
