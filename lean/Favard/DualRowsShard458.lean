import Favard.DualRowsShard458Positive000
import Favard.DualRowsShard458Positive001
import Favard.DualRowsShard458Positive002
import Favard.DualRowsShard458Positive003
import Favard.DualRowsShard458Positive004
import Favard.DualRowsShard458Positive005
import Favard.DualRowsShard458Vertex000
import Favard.DualRowsShard458Vertex001
import Favard.DualRowsShard458Vertex002
import Favard.DualRowsShard458Vertex003
import Favard.DualRowsShard458Vertex004
import Favard.DualRowsShard458Vertex005
import Favard.DualRowsShard458Vertex006
import Favard.DualRowsShard458Vertex007
import Favard.DualRowsShard458Vertex008
import Favard.DualRowsShard458Vertex009
import Favard.DualRowsShard458Vertex010
import Favard.DualRowsShard458Vertex011
import Favard.DualRowsShard458Edge000
import Favard.DualRowsShard458Edge001
import Favard.DualRowsShard458Edge002
import Favard.DualRowsShard458Edge003
import Favard.DualRowsShard458Edge004
import Favard.DualRowsShard458Edge005
import Favard.DualRowsShard458Cell000
import Favard.DualRowsShard458Cell001
import Favard.DualRowsShard458Cell002

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row458Sharded_checked : Checked row458Sharded := by
  refine checked_packed_vertices_split row458Sharded row458Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (joinBlockShard (joinBlockShard (joinBlockShard (joinBlockShard (joinBlockShard (by trivial) row458Sharded_positive_0000) row458Sharded_positive_0128) row458Sharded_positive_0256) row458Sharded_positive_0384) row458Sharded_positive_0512) row458Sharded_positive_0640)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row458Sharded_vertex_0000) row458Sharded_vertex_0032) row458Sharded_vertex_0064) row458Sharded_vertex_0096) row458Sharded_vertex_0128) row458Sharded_vertex_0160) row458Sharded_vertex_0192) row458Sharded_vertex_0224) row458Sharded_vertex_0256) row458Sharded_vertex_0288) row458Sharded_vertex_0320) row458Sharded_vertex_0352)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row458Sharded_edge_0000) row458Sharded_edge_0064) row458Sharded_edge_0128) row458Sharded_edge_0192) row458Sharded_edge_0256) row458Sharded_edge_0320)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row458Sharded_cell_0000) row458Sharded_cell_0032) row458Sharded_cell_0064)
end Favard.DualRows
