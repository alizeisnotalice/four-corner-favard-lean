import Favard.DualRowsShard454Positive000
import Favard.DualRowsShard454Positive001
import Favard.DualRowsShard454Positive002
import Favard.DualRowsShard454Positive003
import Favard.DualRowsShard454Positive004
import Favard.DualRowsShard454Positive005
import Favard.DualRowsShard454Vertex000
import Favard.DualRowsShard454Vertex001
import Favard.DualRowsShard454Vertex002
import Favard.DualRowsShard454Vertex003
import Favard.DualRowsShard454Vertex004
import Favard.DualRowsShard454Vertex005
import Favard.DualRowsShard454Vertex006
import Favard.DualRowsShard454Vertex007
import Favard.DualRowsShard454Vertex008
import Favard.DualRowsShard454Vertex009
import Favard.DualRowsShard454Vertex010
import Favard.DualRowsShard454Vertex011
import Favard.DualRowsShard454Edge000
import Favard.DualRowsShard454Edge001
import Favard.DualRowsShard454Edge002
import Favard.DualRowsShard454Edge003
import Favard.DualRowsShard454Edge004
import Favard.DualRowsShard454Edge005
import Favard.DualRowsShard454Cell000
import Favard.DualRowsShard454Cell001
import Favard.DualRowsShard454Cell002

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row454Sharded_checked : Checked row454Sharded := by
  refine checked_packed_vertices_split row454Sharded row454Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (joinBlockShard (joinBlockShard (joinBlockShard (joinBlockShard (joinBlockShard (by trivial) row454Sharded_positive_0000) row454Sharded_positive_0128) row454Sharded_positive_0256) row454Sharded_positive_0384) row454Sharded_positive_0512) row454Sharded_positive_0640)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row454Sharded_vertex_0000) row454Sharded_vertex_0032) row454Sharded_vertex_0064) row454Sharded_vertex_0096) row454Sharded_vertex_0128) row454Sharded_vertex_0160) row454Sharded_vertex_0192) row454Sharded_vertex_0224) row454Sharded_vertex_0256) row454Sharded_vertex_0288) row454Sharded_vertex_0320) row454Sharded_vertex_0352)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row454Sharded_edge_0000) row454Sharded_edge_0064) row454Sharded_edge_0128) row454Sharded_edge_0192) row454Sharded_edge_0256) row454Sharded_edge_0320)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row454Sharded_cell_0000) row454Sharded_cell_0032) row454Sharded_cell_0064)
end Favard.DualRows
