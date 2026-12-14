import Favard.DualRowsShard3010Positive000
import Favard.DualRowsShard3010Positive001
import Favard.DualRowsShard3010Positive002
import Favard.DualRowsShard3010Positive003
import Favard.DualRowsShard3010Positive004
import Favard.DualRowsShard3010Vertex000
import Favard.DualRowsShard3010Vertex001
import Favard.DualRowsShard3010Vertex002
import Favard.DualRowsShard3010Vertex003
import Favard.DualRowsShard3010Vertex004
import Favard.DualRowsShard3010Vertex005
import Favard.DualRowsShard3010Vertex006
import Favard.DualRowsShard3010Vertex007
import Favard.DualRowsShard3010Vertex008
import Favard.DualRowsShard3010Vertex009
import Favard.DualRowsShard3010Vertex010
import Favard.DualRowsShard3010Vertex011
import Favard.DualRowsShard3010Vertex012
import Favard.DualRowsShard3010Vertex013
import Favard.DualRowsShard3010Vertex014
import Favard.DualRowsShard3010Vertex015
import Favard.DualRowsShard3010Edge000
import Favard.DualRowsShard3010Edge001
import Favard.DualRowsShard3010Edge002
import Favard.DualRowsShard3010Edge003
import Favard.DualRowsShard3010Edge004
import Favard.DualRowsShard3010Cell000
import Favard.DualRowsShard3010Cell001
import Favard.DualRowsShard3010Cell002
import Favard.DualRowsShard3010Cell003

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row3010Sharded_checked : Checked row3010Sharded := by
  refine checked_packed_vertices_affine_split row3010Sharded row3010Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (joinBlockShard (joinBlockShard (joinBlockShard (joinBlockShard (by trivial) row3010Sharded_positive_0000) row3010Sharded_positive_0096) row3010Sharded_positive_0192) row3010Sharded_positive_0288) row3010Sharded_positive_0384)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row3010Sharded_vertex_0000) row3010Sharded_vertex_0016) row3010Sharded_vertex_0032) row3010Sharded_vertex_0048) row3010Sharded_vertex_0064) row3010Sharded_vertex_0080) row3010Sharded_vertex_0096) row3010Sharded_vertex_0112) row3010Sharded_vertex_0128) row3010Sharded_vertex_0144) row3010Sharded_vertex_0160) row3010Sharded_vertex_0176) row3010Sharded_vertex_0192) row3010Sharded_vertex_0208) row3010Sharded_vertex_0224) row3010Sharded_vertex_0240)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row3010Sharded_edge_0000) row3010Sharded_edge_0048) row3010Sharded_edge_0096) row3010Sharded_edge_0144) row3010Sharded_edge_0192)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row3010Sharded_cell_0000) row3010Sharded_cell_0016) row3010Sharded_cell_0032) row3010Sharded_cell_0048)
end Favard.DualRows
