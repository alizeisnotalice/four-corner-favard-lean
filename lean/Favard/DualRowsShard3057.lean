import Favard.DualRowsShard3057Positive000
import Favard.DualRowsShard3057Positive001
import Favard.DualRowsShard3057Positive002
import Favard.DualRowsShard3057Vertex000
import Favard.DualRowsShard3057Vertex001
import Favard.DualRowsShard3057Vertex002
import Favard.DualRowsShard3057Vertex003
import Favard.DualRowsShard3057Vertex004
import Favard.DualRowsShard3057Vertex005
import Favard.DualRowsShard3057Vertex006
import Favard.DualRowsShard3057Vertex007
import Favard.DualRowsShard3057Vertex008
import Favard.DualRowsShard3057Vertex009
import Favard.DualRowsShard3057Edge000
import Favard.DualRowsShard3057Edge001
import Favard.DualRowsShard3057Edge002
import Favard.DualRowsShard3057Cell000
import Favard.DualRowsShard3057Cell001
import Favard.DualRowsShard3057Cell002

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row3057Sharded_checked : Checked row3057Sharded := by
  refine checked_packed_vertices_affine_split row3057Sharded row3057Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (joinBlockShard (joinBlockShard (by trivial) row3057Sharded_positive_0000) row3057Sharded_positive_0096) row3057Sharded_positive_0192)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row3057Sharded_vertex_0000) row3057Sharded_vertex_0016) row3057Sharded_vertex_0032) row3057Sharded_vertex_0048) row3057Sharded_vertex_0064) row3057Sharded_vertex_0080) row3057Sharded_vertex_0096) row3057Sharded_vertex_0112) row3057Sharded_vertex_0128) row3057Sharded_vertex_0144)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row3057Sharded_edge_0000) row3057Sharded_edge_0048) row3057Sharded_edge_0096)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row3057Sharded_cell_0000) row3057Sharded_cell_0016) row3057Sharded_cell_0032)
end Favard.DualRows
