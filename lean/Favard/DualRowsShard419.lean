import Favard.DualRowsShard419Positive000
import Favard.DualRowsShard419Positive001
import Favard.DualRowsShard419Positive002
import Favard.DualRowsShard419Positive003
import Favard.DualRowsShard419Vertex000
import Favard.DualRowsShard419Vertex001
import Favard.DualRowsShard419Vertex002
import Favard.DualRowsShard419Vertex003
import Favard.DualRowsShard419Vertex004
import Favard.DualRowsShard419Vertex005
import Favard.DualRowsShard419Vertex006
import Favard.DualRowsShard419Vertex007
import Favard.DualRowsShard419Vertex008
import Favard.DualRowsShard419Vertex009
import Favard.DualRowsShard419Vertex010
import Favard.DualRowsShard419Vertex011
import Favard.DualRowsShard419Edge000
import Favard.DualRowsShard419Edge001
import Favard.DualRowsShard419Edge002
import Favard.DualRowsShard419Edge003
import Favard.DualRowsShard419Cell000
import Favard.DualRowsShard419Cell001
import Favard.DualRowsShard419Cell002

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row419Sharded_checked : Checked row419Sharded := by
  refine checked_packed_vertices_split row419Sharded row419Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (joinBlockShard (joinBlockShard (joinBlockShard (by trivial) row419Sharded_positive_0000) row419Sharded_positive_0096) row419Sharded_positive_0192) row419Sharded_positive_0288)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row419Sharded_vertex_0000) row419Sharded_vertex_0016) row419Sharded_vertex_0032) row419Sharded_vertex_0048) row419Sharded_vertex_0064) row419Sharded_vertex_0080) row419Sharded_vertex_0096) row419Sharded_vertex_0112) row419Sharded_vertex_0128) row419Sharded_vertex_0144) row419Sharded_vertex_0160) row419Sharded_vertex_0176)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row419Sharded_edge_0000) row419Sharded_edge_0048) row419Sharded_edge_0096) row419Sharded_edge_0144)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row419Sharded_cell_0000) row419Sharded_cell_0016) row419Sharded_cell_0032)
end Favard.DualRows
