import Favard.DualRowsShard3060Positive000
import Favard.DualRowsShard3060Positive001
import Favard.DualRowsShard3060Positive002
import Favard.DualRowsShard3060Vertex000
import Favard.DualRowsShard3060Vertex001
import Favard.DualRowsShard3060Vertex002
import Favard.DualRowsShard3060Vertex003
import Favard.DualRowsShard3060Vertex004
import Favard.DualRowsShard3060Vertex005
import Favard.DualRowsShard3060Vertex006
import Favard.DualRowsShard3060Vertex007
import Favard.DualRowsShard3060Vertex008
import Favard.DualRowsShard3060Vertex009
import Favard.DualRowsShard3060Edge000
import Favard.DualRowsShard3060Edge001
import Favard.DualRowsShard3060Edge002
import Favard.DualRowsShard3060Cell000
import Favard.DualRowsShard3060Cell001
import Favard.DualRowsShard3060Cell002

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row3060Sharded_checked : Checked row3060Sharded := by
  refine checked_packed_vertices_affine_split row3060Sharded row3060Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (joinBlockShard (joinBlockShard (by trivial) row3060Sharded_positive_0000) row3060Sharded_positive_0096) row3060Sharded_positive_0192)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row3060Sharded_vertex_0000) row3060Sharded_vertex_0016) row3060Sharded_vertex_0032) row3060Sharded_vertex_0048) row3060Sharded_vertex_0064) row3060Sharded_vertex_0080) row3060Sharded_vertex_0096) row3060Sharded_vertex_0112) row3060Sharded_vertex_0128) row3060Sharded_vertex_0144)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row3060Sharded_edge_0000) row3060Sharded_edge_0048) row3060Sharded_edge_0096)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row3060Sharded_cell_0000) row3060Sharded_cell_0016) row3060Sharded_cell_0032)
end Favard.DualRows
