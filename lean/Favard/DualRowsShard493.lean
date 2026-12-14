import Favard.DualRowsShard493Positive000
import Favard.DualRowsShard493Positive001
import Favard.DualRowsShard493Positive002
import Favard.DualRowsShard493Positive003
import Favard.DualRowsShard493Positive004
import Favard.DualRowsShard493Positive005
import Favard.DualRowsShard493Vertex000
import Favard.DualRowsShard493Vertex001
import Favard.DualRowsShard493Vertex002
import Favard.DualRowsShard493Vertex003
import Favard.DualRowsShard493Vertex004
import Favard.DualRowsShard493Vertex005
import Favard.DualRowsShard493Vertex006
import Favard.DualRowsShard493Vertex007
import Favard.DualRowsShard493Vertex008
import Favard.DualRowsShard493Vertex009
import Favard.DualRowsShard493Vertex010
import Favard.DualRowsShard493Vertex011
import Favard.DualRowsShard493Edge000
import Favard.DualRowsShard493Edge001
import Favard.DualRowsShard493Edge002
import Favard.DualRowsShard493Edge003
import Favard.DualRowsShard493Edge004
import Favard.DualRowsShard493Edge005
import Favard.DualRowsShard493Cell000
import Favard.DualRowsShard493Cell001
import Favard.DualRowsShard493Cell002

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row493Sharded_checked : Checked row493Sharded := by
  refine checked_packed_vertices_split row493Sharded row493Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (joinBlockShard (joinBlockShard (joinBlockShard (joinBlockShard (joinBlockShard (by trivial) row493Sharded_positive_0000) row493Sharded_positive_0128) row493Sharded_positive_0256) row493Sharded_positive_0384) row493Sharded_positive_0512) row493Sharded_positive_0640)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row493Sharded_vertex_0000) row493Sharded_vertex_0032) row493Sharded_vertex_0064) row493Sharded_vertex_0096) row493Sharded_vertex_0128) row493Sharded_vertex_0160) row493Sharded_vertex_0192) row493Sharded_vertex_0224) row493Sharded_vertex_0256) row493Sharded_vertex_0288) row493Sharded_vertex_0320) row493Sharded_vertex_0352)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row493Sharded_edge_0000) row493Sharded_edge_0064) row493Sharded_edge_0128) row493Sharded_edge_0192) row493Sharded_edge_0256) row493Sharded_edge_0320)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row493Sharded_cell_0000) row493Sharded_cell_0032) row493Sharded_cell_0064)
end Favard.DualRows
