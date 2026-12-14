import Favard.DualRowsShard3011Positive000
import Favard.DualRowsShard3011Positive001
import Favard.DualRowsShard3011Positive002
import Favard.DualRowsShard3011Positive003
import Favard.DualRowsShard3011Positive004
import Favard.DualRowsShard3011Vertex000
import Favard.DualRowsShard3011Vertex001
import Favard.DualRowsShard3011Vertex002
import Favard.DualRowsShard3011Vertex003
import Favard.DualRowsShard3011Vertex004
import Favard.DualRowsShard3011Vertex005
import Favard.DualRowsShard3011Vertex006
import Favard.DualRowsShard3011Vertex007
import Favard.DualRowsShard3011Vertex008
import Favard.DualRowsShard3011Vertex009
import Favard.DualRowsShard3011Vertex010
import Favard.DualRowsShard3011Vertex011
import Favard.DualRowsShard3011Vertex012
import Favard.DualRowsShard3011Vertex013
import Favard.DualRowsShard3011Vertex014
import Favard.DualRowsShard3011Vertex015
import Favard.DualRowsShard3011Edge000
import Favard.DualRowsShard3011Edge001
import Favard.DualRowsShard3011Edge002
import Favard.DualRowsShard3011Edge003
import Favard.DualRowsShard3011Edge004
import Favard.DualRowsShard3011Cell000
import Favard.DualRowsShard3011Cell001
import Favard.DualRowsShard3011Cell002
import Favard.DualRowsShard3011Cell003

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row3011Sharded_checked : Checked row3011Sharded := by
  refine checked_packed_vertices_affine_split row3011Sharded row3011Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (joinBlockShard (joinBlockShard (joinBlockShard (joinBlockShard (by trivial) row3011Sharded_positive_0000) row3011Sharded_positive_0096) row3011Sharded_positive_0192) row3011Sharded_positive_0288) row3011Sharded_positive_0384)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row3011Sharded_vertex_0000) row3011Sharded_vertex_0016) row3011Sharded_vertex_0032) row3011Sharded_vertex_0048) row3011Sharded_vertex_0064) row3011Sharded_vertex_0080) row3011Sharded_vertex_0096) row3011Sharded_vertex_0112) row3011Sharded_vertex_0128) row3011Sharded_vertex_0144) row3011Sharded_vertex_0160) row3011Sharded_vertex_0176) row3011Sharded_vertex_0192) row3011Sharded_vertex_0208) row3011Sharded_vertex_0224) row3011Sharded_vertex_0240)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row3011Sharded_edge_0000) row3011Sharded_edge_0048) row3011Sharded_edge_0096) row3011Sharded_edge_0144) row3011Sharded_edge_0192)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row3011Sharded_cell_0000) row3011Sharded_cell_0016) row3011Sharded_cell_0032) row3011Sharded_cell_0048)
end Favard.DualRows
