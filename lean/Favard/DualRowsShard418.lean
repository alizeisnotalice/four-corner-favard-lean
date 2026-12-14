import Favard.DualRowsShard418Positive000
import Favard.DualRowsShard418Positive001
import Favard.DualRowsShard418Positive002
import Favard.DualRowsShard418Positive003
import Favard.DualRowsShard418Vertex000
import Favard.DualRowsShard418Vertex001
import Favard.DualRowsShard418Vertex002
import Favard.DualRowsShard418Vertex003
import Favard.DualRowsShard418Vertex004
import Favard.DualRowsShard418Vertex005
import Favard.DualRowsShard418Vertex006
import Favard.DualRowsShard418Vertex007
import Favard.DualRowsShard418Vertex008
import Favard.DualRowsShard418Vertex009
import Favard.DualRowsShard418Vertex010
import Favard.DualRowsShard418Vertex011
import Favard.DualRowsShard418Edge000
import Favard.DualRowsShard418Edge001
import Favard.DualRowsShard418Edge002
import Favard.DualRowsShard418Edge003
import Favard.DualRowsShard418Cell000
import Favard.DualRowsShard418Cell001
import Favard.DualRowsShard418Cell002

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row418Sharded_checked : Checked row418Sharded := by
  refine checked_packed_vertices_split row418Sharded row418Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (joinBlockShard (joinBlockShard (joinBlockShard (by trivial) row418Sharded_positive_0000) row418Sharded_positive_0096) row418Sharded_positive_0192) row418Sharded_positive_0288)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row418Sharded_vertex_0000) row418Sharded_vertex_0016) row418Sharded_vertex_0032) row418Sharded_vertex_0048) row418Sharded_vertex_0064) row418Sharded_vertex_0080) row418Sharded_vertex_0096) row418Sharded_vertex_0112) row418Sharded_vertex_0128) row418Sharded_vertex_0144) row418Sharded_vertex_0160) row418Sharded_vertex_0176)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row418Sharded_edge_0000) row418Sharded_edge_0048) row418Sharded_edge_0096) row418Sharded_edge_0144)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row418Sharded_cell_0000) row418Sharded_cell_0016) row418Sharded_cell_0032)
end Favard.DualRows
