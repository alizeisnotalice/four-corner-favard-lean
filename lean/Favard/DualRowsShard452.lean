import Favard.DualRowsShard452Positive000
import Favard.DualRowsShard452Positive001
import Favard.DualRowsShard452Positive002
import Favard.DualRowsShard452Positive003
import Favard.DualRowsShard452Positive004
import Favard.DualRowsShard452Positive005
import Favard.DualRowsShard452Vertex000
import Favard.DualRowsShard452Vertex001
import Favard.DualRowsShard452Vertex002
import Favard.DualRowsShard452Vertex003
import Favard.DualRowsShard452Vertex004
import Favard.DualRowsShard452Vertex005
import Favard.DualRowsShard452Vertex006
import Favard.DualRowsShard452Vertex007
import Favard.DualRowsShard452Vertex008
import Favard.DualRowsShard452Vertex009
import Favard.DualRowsShard452Vertex010
import Favard.DualRowsShard452Vertex011
import Favard.DualRowsShard452Edge000
import Favard.DualRowsShard452Edge001
import Favard.DualRowsShard452Edge002
import Favard.DualRowsShard452Edge003
import Favard.DualRowsShard452Edge004
import Favard.DualRowsShard452Edge005
import Favard.DualRowsShard452Cell000
import Favard.DualRowsShard452Cell001
import Favard.DualRowsShard452Cell002

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row452Sharded_checked : Checked row452Sharded := by
  refine checked_packed_vertices_split row452Sharded row452Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (joinBlockShard (joinBlockShard (joinBlockShard (joinBlockShard (joinBlockShard (by trivial) row452Sharded_positive_0000) row452Sharded_positive_0128) row452Sharded_positive_0256) row452Sharded_positive_0384) row452Sharded_positive_0512) row452Sharded_positive_0640)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row452Sharded_vertex_0000) row452Sharded_vertex_0032) row452Sharded_vertex_0064) row452Sharded_vertex_0096) row452Sharded_vertex_0128) row452Sharded_vertex_0160) row452Sharded_vertex_0192) row452Sharded_vertex_0224) row452Sharded_vertex_0256) row452Sharded_vertex_0288) row452Sharded_vertex_0320) row452Sharded_vertex_0352)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row452Sharded_edge_0000) row452Sharded_edge_0064) row452Sharded_edge_0128) row452Sharded_edge_0192) row452Sharded_edge_0256) row452Sharded_edge_0320)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row452Sharded_cell_0000) row452Sharded_cell_0032) row452Sharded_cell_0064)
end Favard.DualRows
