import Favard.DualRowsShard3008Positive000
import Favard.DualRowsShard3008Positive001
import Favard.DualRowsShard3008Positive002
import Favard.DualRowsShard3008Positive003
import Favard.DualRowsShard3008Vertex000
import Favard.DualRowsShard3008Vertex001
import Favard.DualRowsShard3008Vertex002
import Favard.DualRowsShard3008Vertex003
import Favard.DualRowsShard3008Vertex004
import Favard.DualRowsShard3008Vertex005
import Favard.DualRowsShard3008Vertex006
import Favard.DualRowsShard3008Vertex007
import Favard.DualRowsShard3008Vertex008
import Favard.DualRowsShard3008Vertex009
import Favard.DualRowsShard3008Vertex010
import Favard.DualRowsShard3008Vertex011
import Favard.DualRowsShard3008Vertex012
import Favard.DualRowsShard3008Edge000
import Favard.DualRowsShard3008Edge001
import Favard.DualRowsShard3008Edge002
import Favard.DualRowsShard3008Edge003
import Favard.DualRowsShard3008Cell000
import Favard.DualRowsShard3008Cell001
import Favard.DualRowsShard3008Cell002

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row3008Sharded_checked : Checked row3008Sharded := by
  refine checked_packed_vertices_affine_split row3008Sharded row3008Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (joinBlockShard (joinBlockShard (joinBlockShard (by trivial) row3008Sharded_positive_0000) row3008Sharded_positive_0096) row3008Sharded_positive_0192) row3008Sharded_positive_0288)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row3008Sharded_vertex_0000) row3008Sharded_vertex_0016) row3008Sharded_vertex_0032) row3008Sharded_vertex_0048) row3008Sharded_vertex_0064) row3008Sharded_vertex_0080) row3008Sharded_vertex_0096) row3008Sharded_vertex_0112) row3008Sharded_vertex_0128) row3008Sharded_vertex_0144) row3008Sharded_vertex_0160) row3008Sharded_vertex_0176) row3008Sharded_vertex_0192)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row3008Sharded_edge_0000) row3008Sharded_edge_0048) row3008Sharded_edge_0096) row3008Sharded_edge_0144)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row3008Sharded_cell_0000) row3008Sharded_cell_0016) row3008Sharded_cell_0032)
end Favard.DualRows
