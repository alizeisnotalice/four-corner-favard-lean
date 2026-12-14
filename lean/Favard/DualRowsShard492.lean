import Favard.DualRowsShard492Positive000
import Favard.DualRowsShard492Positive001
import Favard.DualRowsShard492Positive002
import Favard.DualRowsShard492Positive003
import Favard.DualRowsShard492Positive004
import Favard.DualRowsShard492Positive005
import Favard.DualRowsShard492Vertex000
import Favard.DualRowsShard492Vertex001
import Favard.DualRowsShard492Vertex002
import Favard.DualRowsShard492Vertex003
import Favard.DualRowsShard492Vertex004
import Favard.DualRowsShard492Vertex005
import Favard.DualRowsShard492Vertex006
import Favard.DualRowsShard492Vertex007
import Favard.DualRowsShard492Vertex008
import Favard.DualRowsShard492Vertex009
import Favard.DualRowsShard492Vertex010
import Favard.DualRowsShard492Vertex011
import Favard.DualRowsShard492Edge000
import Favard.DualRowsShard492Edge001
import Favard.DualRowsShard492Edge002
import Favard.DualRowsShard492Edge003
import Favard.DualRowsShard492Edge004
import Favard.DualRowsShard492Edge005
import Favard.DualRowsShard492Cell000
import Favard.DualRowsShard492Cell001
import Favard.DualRowsShard492Cell002

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row492Sharded_checked : Checked row492Sharded := by
  refine checked_packed_vertices_split row492Sharded row492Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (joinBlockShard (joinBlockShard (joinBlockShard (joinBlockShard (joinBlockShard (by trivial) row492Sharded_positive_0000) row492Sharded_positive_0128) row492Sharded_positive_0256) row492Sharded_positive_0384) row492Sharded_positive_0512) row492Sharded_positive_0640)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row492Sharded_vertex_0000) row492Sharded_vertex_0032) row492Sharded_vertex_0064) row492Sharded_vertex_0096) row492Sharded_vertex_0128) row492Sharded_vertex_0160) row492Sharded_vertex_0192) row492Sharded_vertex_0224) row492Sharded_vertex_0256) row492Sharded_vertex_0288) row492Sharded_vertex_0320) row492Sharded_vertex_0352)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row492Sharded_edge_0000) row492Sharded_edge_0064) row492Sharded_edge_0128) row492Sharded_edge_0192) row492Sharded_edge_0256) row492Sharded_edge_0320)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row492Sharded_cell_0000) row492Sharded_cell_0032) row492Sharded_cell_0064)
end Favard.DualRows
