import Favard.DualRowsShard437Positive000
import Favard.DualRowsShard437Positive001
import Favard.DualRowsShard437Positive002
import Favard.DualRowsShard437Positive003
import Favard.DualRowsShard437Vertex000
import Favard.DualRowsShard437Vertex001
import Favard.DualRowsShard437Vertex002
import Favard.DualRowsShard437Vertex003
import Favard.DualRowsShard437Vertex004
import Favard.DualRowsShard437Vertex005
import Favard.DualRowsShard437Vertex006
import Favard.DualRowsShard437Vertex007
import Favard.DualRowsShard437Vertex008
import Favard.DualRowsShard437Vertex009
import Favard.DualRowsShard437Vertex010
import Favard.DualRowsShard437Vertex011
import Favard.DualRowsShard437Edge000
import Favard.DualRowsShard437Edge001
import Favard.DualRowsShard437Edge002
import Favard.DualRowsShard437Edge003
import Favard.DualRowsShard437Cell000
import Favard.DualRowsShard437Cell001
import Favard.DualRowsShard437Cell002

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row437Sharded_checked : Checked row437Sharded := by
  refine checked_packed_vertices_affine_split row437Sharded row437Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (joinBlockShard (joinBlockShard (joinBlockShard (by trivial) row437Sharded_positive_0000) row437Sharded_positive_0096) row437Sharded_positive_0192) row437Sharded_positive_0288)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row437Sharded_vertex_0000) row437Sharded_vertex_0016) row437Sharded_vertex_0032) row437Sharded_vertex_0048) row437Sharded_vertex_0064) row437Sharded_vertex_0080) row437Sharded_vertex_0096) row437Sharded_vertex_0112) row437Sharded_vertex_0128) row437Sharded_vertex_0144) row437Sharded_vertex_0160) row437Sharded_vertex_0176)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row437Sharded_edge_0000) row437Sharded_edge_0048) row437Sharded_edge_0096) row437Sharded_edge_0144)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row437Sharded_cell_0000) row437Sharded_cell_0016) row437Sharded_cell_0032)
end Favard.DualRows
