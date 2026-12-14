import Favard.DualRowsShard3059Positive000
import Favard.DualRowsShard3059Positive001
import Favard.DualRowsShard3059Positive002
import Favard.DualRowsShard3059Vertex000
import Favard.DualRowsShard3059Vertex001
import Favard.DualRowsShard3059Vertex002
import Favard.DualRowsShard3059Vertex003
import Favard.DualRowsShard3059Vertex004
import Favard.DualRowsShard3059Vertex005
import Favard.DualRowsShard3059Vertex006
import Favard.DualRowsShard3059Vertex007
import Favard.DualRowsShard3059Vertex008
import Favard.DualRowsShard3059Vertex009
import Favard.DualRowsShard3059Edge000
import Favard.DualRowsShard3059Edge001
import Favard.DualRowsShard3059Edge002
import Favard.DualRowsShard3059Cell000
import Favard.DualRowsShard3059Cell001
import Favard.DualRowsShard3059Cell002

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row3059Sharded_checked : Checked row3059Sharded := by
  refine checked_packed_vertices_affine_split row3059Sharded row3059Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (joinBlockShard (joinBlockShard (by trivial) row3059Sharded_positive_0000) row3059Sharded_positive_0096) row3059Sharded_positive_0192)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row3059Sharded_vertex_0000) row3059Sharded_vertex_0016) row3059Sharded_vertex_0032) row3059Sharded_vertex_0048) row3059Sharded_vertex_0064) row3059Sharded_vertex_0080) row3059Sharded_vertex_0096) row3059Sharded_vertex_0112) row3059Sharded_vertex_0128) row3059Sharded_vertex_0144)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row3059Sharded_edge_0000) row3059Sharded_edge_0048) row3059Sharded_edge_0096)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row3059Sharded_cell_0000) row3059Sharded_cell_0016) row3059Sharded_cell_0032)
end Favard.DualRows
