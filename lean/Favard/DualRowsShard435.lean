import Favard.DualRowsShard435Positive000
import Favard.DualRowsShard435Positive001
import Favard.DualRowsShard435Positive002
import Favard.DualRowsShard435Positive003
import Favard.DualRowsShard435Vertex000
import Favard.DualRowsShard435Vertex001
import Favard.DualRowsShard435Vertex002
import Favard.DualRowsShard435Vertex003
import Favard.DualRowsShard435Vertex004
import Favard.DualRowsShard435Vertex005
import Favard.DualRowsShard435Vertex006
import Favard.DualRowsShard435Vertex007
import Favard.DualRowsShard435Vertex008
import Favard.DualRowsShard435Vertex009
import Favard.DualRowsShard435Vertex010
import Favard.DualRowsShard435Vertex011
import Favard.DualRowsShard435Edge000
import Favard.DualRowsShard435Edge001
import Favard.DualRowsShard435Edge002
import Favard.DualRowsShard435Edge003
import Favard.DualRowsShard435Cell000
import Favard.DualRowsShard435Cell001
import Favard.DualRowsShard435Cell002

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row435Sharded_checked : Checked row435Sharded := by
  refine checked_packed_vertices_affine_split row435Sharded row435Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (joinBlockShard (joinBlockShard (joinBlockShard (by trivial) row435Sharded_positive_0000) row435Sharded_positive_0096) row435Sharded_positive_0192) row435Sharded_positive_0288)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row435Sharded_vertex_0000) row435Sharded_vertex_0016) row435Sharded_vertex_0032) row435Sharded_vertex_0048) row435Sharded_vertex_0064) row435Sharded_vertex_0080) row435Sharded_vertex_0096) row435Sharded_vertex_0112) row435Sharded_vertex_0128) row435Sharded_vertex_0144) row435Sharded_vertex_0160) row435Sharded_vertex_0176)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row435Sharded_edge_0000) row435Sharded_edge_0048) row435Sharded_edge_0096) row435Sharded_edge_0144)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row435Sharded_cell_0000) row435Sharded_cell_0016) row435Sharded_cell_0032)
end Favard.DualRows
