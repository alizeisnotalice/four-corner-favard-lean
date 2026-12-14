import Favard.DualRowsShard495Positive000
import Favard.DualRowsShard495Positive001
import Favard.DualRowsShard495Positive002
import Favard.DualRowsShard495Positive003
import Favard.DualRowsShard495Positive004
import Favard.DualRowsShard495Positive005
import Favard.DualRowsShard495Vertex000
import Favard.DualRowsShard495Vertex001
import Favard.DualRowsShard495Vertex002
import Favard.DualRowsShard495Vertex003
import Favard.DualRowsShard495Vertex004
import Favard.DualRowsShard495Vertex005
import Favard.DualRowsShard495Vertex006
import Favard.DualRowsShard495Vertex007
import Favard.DualRowsShard495Vertex008
import Favard.DualRowsShard495Vertex009
import Favard.DualRowsShard495Vertex010
import Favard.DualRowsShard495Vertex011
import Favard.DualRowsShard495Edge000
import Favard.DualRowsShard495Edge001
import Favard.DualRowsShard495Edge002
import Favard.DualRowsShard495Edge003
import Favard.DualRowsShard495Edge004
import Favard.DualRowsShard495Edge005
import Favard.DualRowsShard495Cell000
import Favard.DualRowsShard495Cell001
import Favard.DualRowsShard495Cell002

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row495Sharded_checked : Checked row495Sharded := by
  refine checked_packed_vertices_split row495Sharded row495Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (joinBlockShard (joinBlockShard (joinBlockShard (joinBlockShard (joinBlockShard (by trivial) row495Sharded_positive_0000) row495Sharded_positive_0128) row495Sharded_positive_0256) row495Sharded_positive_0384) row495Sharded_positive_0512) row495Sharded_positive_0640)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row495Sharded_vertex_0000) row495Sharded_vertex_0032) row495Sharded_vertex_0064) row495Sharded_vertex_0096) row495Sharded_vertex_0128) row495Sharded_vertex_0160) row495Sharded_vertex_0192) row495Sharded_vertex_0224) row495Sharded_vertex_0256) row495Sharded_vertex_0288) row495Sharded_vertex_0320) row495Sharded_vertex_0352)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row495Sharded_edge_0000) row495Sharded_edge_0064) row495Sharded_edge_0128) row495Sharded_edge_0192) row495Sharded_edge_0256) row495Sharded_edge_0320)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row495Sharded_cell_0000) row495Sharded_cell_0032) row495Sharded_cell_0064)
end Favard.DualRows
