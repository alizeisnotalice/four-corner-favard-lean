import Favard.DualRowsShard439Positive000
import Favard.DualRowsShard439Positive001
import Favard.DualRowsShard439Positive002
import Favard.DualRowsShard439Positive003
import Favard.DualRowsShard439Vertex000
import Favard.DualRowsShard439Vertex001
import Favard.DualRowsShard439Vertex002
import Favard.DualRowsShard439Vertex003
import Favard.DualRowsShard439Vertex004
import Favard.DualRowsShard439Vertex005
import Favard.DualRowsShard439Vertex006
import Favard.DualRowsShard439Vertex007
import Favard.DualRowsShard439Vertex008
import Favard.DualRowsShard439Vertex009
import Favard.DualRowsShard439Vertex010
import Favard.DualRowsShard439Vertex011
import Favard.DualRowsShard439Edge000
import Favard.DualRowsShard439Edge001
import Favard.DualRowsShard439Edge002
import Favard.DualRowsShard439Edge003
import Favard.DualRowsShard439Cell000
import Favard.DualRowsShard439Cell001
import Favard.DualRowsShard439Cell002

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row439Sharded_checked : Checked row439Sharded := by
  refine checked_packed_vertices_affine_split row439Sharded row439Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (joinBlockShard (joinBlockShard (joinBlockShard (by trivial) row439Sharded_positive_0000) row439Sharded_positive_0096) row439Sharded_positive_0192) row439Sharded_positive_0288)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row439Sharded_vertex_0000) row439Sharded_vertex_0016) row439Sharded_vertex_0032) row439Sharded_vertex_0048) row439Sharded_vertex_0064) row439Sharded_vertex_0080) row439Sharded_vertex_0096) row439Sharded_vertex_0112) row439Sharded_vertex_0128) row439Sharded_vertex_0144) row439Sharded_vertex_0160) row439Sharded_vertex_0176)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row439Sharded_edge_0000) row439Sharded_edge_0048) row439Sharded_edge_0096) row439Sharded_edge_0144)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row439Sharded_cell_0000) row439Sharded_cell_0016) row439Sharded_cell_0032)
end Favard.DualRows
