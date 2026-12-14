import Favard.DualRowsShard416Positive000
import Favard.DualRowsShard416Positive001
import Favard.DualRowsShard416Positive002
import Favard.DualRowsShard416Positive003
import Favard.DualRowsShard416Vertex000
import Favard.DualRowsShard416Vertex001
import Favard.DualRowsShard416Vertex002
import Favard.DualRowsShard416Vertex003
import Favard.DualRowsShard416Vertex004
import Favard.DualRowsShard416Vertex005
import Favard.DualRowsShard416Vertex006
import Favard.DualRowsShard416Vertex007
import Favard.DualRowsShard416Vertex008
import Favard.DualRowsShard416Vertex009
import Favard.DualRowsShard416Vertex010
import Favard.DualRowsShard416Vertex011
import Favard.DualRowsShard416Edge000
import Favard.DualRowsShard416Edge001
import Favard.DualRowsShard416Edge002
import Favard.DualRowsShard416Edge003
import Favard.DualRowsShard416Cell000
import Favard.DualRowsShard416Cell001
import Favard.DualRowsShard416Cell002

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row416Sharded_checked : Checked row416Sharded := by
  refine checked_packed_vertices_split row416Sharded row416Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (joinBlockShard (joinBlockShard (joinBlockShard (by trivial) row416Sharded_positive_0000) row416Sharded_positive_0096) row416Sharded_positive_0192) row416Sharded_positive_0288)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row416Sharded_vertex_0000) row416Sharded_vertex_0016) row416Sharded_vertex_0032) row416Sharded_vertex_0048) row416Sharded_vertex_0064) row416Sharded_vertex_0080) row416Sharded_vertex_0096) row416Sharded_vertex_0112) row416Sharded_vertex_0128) row416Sharded_vertex_0144) row416Sharded_vertex_0160) row416Sharded_vertex_0176)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row416Sharded_edge_0000) row416Sharded_edge_0048) row416Sharded_edge_0096) row416Sharded_edge_0144)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row416Sharded_cell_0000) row416Sharded_cell_0016) row416Sharded_cell_0032)
end Favard.DualRows
