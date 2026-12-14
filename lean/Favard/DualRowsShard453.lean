import Favard.DualRowsShard453Positive000
import Favard.DualRowsShard453Positive001
import Favard.DualRowsShard453Positive002
import Favard.DualRowsShard453Positive003
import Favard.DualRowsShard453Positive004
import Favard.DualRowsShard453Positive005
import Favard.DualRowsShard453Vertex000
import Favard.DualRowsShard453Vertex001
import Favard.DualRowsShard453Vertex002
import Favard.DualRowsShard453Vertex003
import Favard.DualRowsShard453Vertex004
import Favard.DualRowsShard453Vertex005
import Favard.DualRowsShard453Vertex006
import Favard.DualRowsShard453Vertex007
import Favard.DualRowsShard453Vertex008
import Favard.DualRowsShard453Vertex009
import Favard.DualRowsShard453Vertex010
import Favard.DualRowsShard453Vertex011
import Favard.DualRowsShard453Edge000
import Favard.DualRowsShard453Edge001
import Favard.DualRowsShard453Edge002
import Favard.DualRowsShard453Edge003
import Favard.DualRowsShard453Edge004
import Favard.DualRowsShard453Edge005
import Favard.DualRowsShard453Cell000
import Favard.DualRowsShard453Cell001
import Favard.DualRowsShard453Cell002

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row453Sharded_checked : Checked row453Sharded := by
  refine checked_packed_vertices_split row453Sharded row453Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (joinBlockShard (joinBlockShard (joinBlockShard (joinBlockShard (joinBlockShard (by trivial) row453Sharded_positive_0000) row453Sharded_positive_0128) row453Sharded_positive_0256) row453Sharded_positive_0384) row453Sharded_positive_0512) row453Sharded_positive_0640)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row453Sharded_vertex_0000) row453Sharded_vertex_0032) row453Sharded_vertex_0064) row453Sharded_vertex_0096) row453Sharded_vertex_0128) row453Sharded_vertex_0160) row453Sharded_vertex_0192) row453Sharded_vertex_0224) row453Sharded_vertex_0256) row453Sharded_vertex_0288) row453Sharded_vertex_0320) row453Sharded_vertex_0352)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row453Sharded_edge_0000) row453Sharded_edge_0064) row453Sharded_edge_0128) row453Sharded_edge_0192) row453Sharded_edge_0256) row453Sharded_edge_0320)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row453Sharded_cell_0000) row453Sharded_cell_0032) row453Sharded_cell_0064)
end Favard.DualRows
