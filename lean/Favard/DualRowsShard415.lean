import Favard.DualRowsShard415Positive000
import Favard.DualRowsShard415Positive001
import Favard.DualRowsShard415Positive002
import Favard.DualRowsShard415Positive003
import Favard.DualRowsShard415Vertex000
import Favard.DualRowsShard415Vertex001
import Favard.DualRowsShard415Vertex002
import Favard.DualRowsShard415Vertex003
import Favard.DualRowsShard415Vertex004
import Favard.DualRowsShard415Vertex005
import Favard.DualRowsShard415Vertex006
import Favard.DualRowsShard415Vertex007
import Favard.DualRowsShard415Vertex008
import Favard.DualRowsShard415Vertex009
import Favard.DualRowsShard415Vertex010
import Favard.DualRowsShard415Vertex011
import Favard.DualRowsShard415Edge000
import Favard.DualRowsShard415Edge001
import Favard.DualRowsShard415Edge002
import Favard.DualRowsShard415Edge003
import Favard.DualRowsShard415Cell000
import Favard.DualRowsShard415Cell001
import Favard.DualRowsShard415Cell002

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row415Sharded_checked : Checked row415Sharded := by
  refine checked_packed_vertices_split row415Sharded row415Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (joinBlockShard (joinBlockShard (joinBlockShard (by trivial) row415Sharded_positive_0000) row415Sharded_positive_0096) row415Sharded_positive_0192) row415Sharded_positive_0288)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row415Sharded_vertex_0000) row415Sharded_vertex_0016) row415Sharded_vertex_0032) row415Sharded_vertex_0048) row415Sharded_vertex_0064) row415Sharded_vertex_0080) row415Sharded_vertex_0096) row415Sharded_vertex_0112) row415Sharded_vertex_0128) row415Sharded_vertex_0144) row415Sharded_vertex_0160) row415Sharded_vertex_0176)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row415Sharded_edge_0000) row415Sharded_edge_0048) row415Sharded_edge_0096) row415Sharded_edge_0144)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row415Sharded_cell_0000) row415Sharded_cell_0016) row415Sharded_cell_0032)
end Favard.DualRows
