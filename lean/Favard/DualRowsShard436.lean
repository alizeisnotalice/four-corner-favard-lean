import Favard.DualRowsShard436Positive000
import Favard.DualRowsShard436Positive001
import Favard.DualRowsShard436Positive002
import Favard.DualRowsShard436Positive003
import Favard.DualRowsShard436Vertex000
import Favard.DualRowsShard436Vertex001
import Favard.DualRowsShard436Vertex002
import Favard.DualRowsShard436Vertex003
import Favard.DualRowsShard436Vertex004
import Favard.DualRowsShard436Vertex005
import Favard.DualRowsShard436Vertex006
import Favard.DualRowsShard436Vertex007
import Favard.DualRowsShard436Vertex008
import Favard.DualRowsShard436Vertex009
import Favard.DualRowsShard436Vertex010
import Favard.DualRowsShard436Vertex011
import Favard.DualRowsShard436Edge000
import Favard.DualRowsShard436Edge001
import Favard.DualRowsShard436Edge002
import Favard.DualRowsShard436Edge003
import Favard.DualRowsShard436Cell000
import Favard.DualRowsShard436Cell001
import Favard.DualRowsShard436Cell002

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row436Sharded_checked : Checked row436Sharded := by
  refine checked_packed_vertices_affine_split row436Sharded row436Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (joinBlockShard (joinBlockShard (joinBlockShard (by trivial) row436Sharded_positive_0000) row436Sharded_positive_0096) row436Sharded_positive_0192) row436Sharded_positive_0288)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row436Sharded_vertex_0000) row436Sharded_vertex_0016) row436Sharded_vertex_0032) row436Sharded_vertex_0048) row436Sharded_vertex_0064) row436Sharded_vertex_0080) row436Sharded_vertex_0096) row436Sharded_vertex_0112) row436Sharded_vertex_0128) row436Sharded_vertex_0144) row436Sharded_vertex_0160) row436Sharded_vertex_0176)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row436Sharded_edge_0000) row436Sharded_edge_0048) row436Sharded_edge_0096) row436Sharded_edge_0144)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row436Sharded_cell_0000) row436Sharded_cell_0016) row436Sharded_cell_0032)
end Favard.DualRows
