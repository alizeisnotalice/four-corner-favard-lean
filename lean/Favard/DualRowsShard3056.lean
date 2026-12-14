import Favard.DualRowsShard3056Positive000
import Favard.DualRowsShard3056Positive001
import Favard.DualRowsShard3056Positive002
import Favard.DualRowsShard3056Vertex000
import Favard.DualRowsShard3056Vertex001
import Favard.DualRowsShard3056Vertex002
import Favard.DualRowsShard3056Vertex003
import Favard.DualRowsShard3056Vertex004
import Favard.DualRowsShard3056Vertex005
import Favard.DualRowsShard3056Vertex006
import Favard.DualRowsShard3056Vertex007
import Favard.DualRowsShard3056Vertex008
import Favard.DualRowsShard3056Vertex009
import Favard.DualRowsShard3056Edge000
import Favard.DualRowsShard3056Edge001
import Favard.DualRowsShard3056Edge002
import Favard.DualRowsShard3056Cell000
import Favard.DualRowsShard3056Cell001
import Favard.DualRowsShard3056Cell002

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row3056Sharded_checked : Checked row3056Sharded := by
  refine checked_packed_vertices_affine_split row3056Sharded row3056Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (joinBlockShard (joinBlockShard (by trivial) row3056Sharded_positive_0000) row3056Sharded_positive_0096) row3056Sharded_positive_0192)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row3056Sharded_vertex_0000) row3056Sharded_vertex_0016) row3056Sharded_vertex_0032) row3056Sharded_vertex_0048) row3056Sharded_vertex_0064) row3056Sharded_vertex_0080) row3056Sharded_vertex_0096) row3056Sharded_vertex_0112) row3056Sharded_vertex_0128) row3056Sharded_vertex_0144)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row3056Sharded_edge_0000) row3056Sharded_edge_0048) row3056Sharded_edge_0096)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row3056Sharded_cell_0000) row3056Sharded_cell_0016) row3056Sharded_cell_0032)
end Favard.DualRows
