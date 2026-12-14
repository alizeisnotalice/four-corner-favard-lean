import Favard.DualRowsShard450Positive000
import Favard.DualRowsShard450Positive001
import Favard.DualRowsShard450Positive002
import Favard.DualRowsShard450Positive003
import Favard.DualRowsShard450Vertex000
import Favard.DualRowsShard450Vertex001
import Favard.DualRowsShard450Vertex002
import Favard.DualRowsShard450Vertex003
import Favard.DualRowsShard450Vertex004
import Favard.DualRowsShard450Vertex005
import Favard.DualRowsShard450Vertex006
import Favard.DualRowsShard450Vertex007
import Favard.DualRowsShard450Vertex008
import Favard.DualRowsShard450Vertex009
import Favard.DualRowsShard450Vertex010
import Favard.DualRowsShard450Vertex011
import Favard.DualRowsShard450Edge000
import Favard.DualRowsShard450Edge001
import Favard.DualRowsShard450Edge002
import Favard.DualRowsShard450Edge003
import Favard.DualRowsShard450Cell000
import Favard.DualRowsShard450Cell001
import Favard.DualRowsShard450Cell002

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row450Sharded_checked : Checked row450Sharded := by
  refine checked_packed_vertices_affine_split row450Sharded row450Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (joinBlockShard (joinBlockShard (joinBlockShard (by trivial) row450Sharded_positive_0000) row450Sharded_positive_0096) row450Sharded_positive_0192) row450Sharded_positive_0288)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row450Sharded_vertex_0000) row450Sharded_vertex_0016) row450Sharded_vertex_0032) row450Sharded_vertex_0048) row450Sharded_vertex_0064) row450Sharded_vertex_0080) row450Sharded_vertex_0096) row450Sharded_vertex_0112) row450Sharded_vertex_0128) row450Sharded_vertex_0144) row450Sharded_vertex_0160) row450Sharded_vertex_0176)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row450Sharded_edge_0000) row450Sharded_edge_0048) row450Sharded_edge_0096) row450Sharded_edge_0144)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row450Sharded_cell_0000) row450Sharded_cell_0016) row450Sharded_cell_0032)
end Favard.DualRows
