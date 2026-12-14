import Favard.DualRowsShard337Positive000
import Favard.DualRowsShard337Positive001
import Favard.DualRowsShard337Vertex000
import Favard.DualRowsShard337Vertex001
import Favard.DualRowsShard337Vertex002
import Favard.DualRowsShard337Vertex003
import Favard.DualRowsShard337Vertex004
import Favard.DualRowsShard337Vertex005
import Favard.DualRowsShard337Edge000
import Favard.DualRowsShard337Edge001
import Favard.DualRowsShard337Cell000
import Favard.DualRowsShard337Cell001

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row337Sharded_checked : Checked row337Sharded := by
  refine checked_packed_vertices_split row337Sharded row337Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (joinBlockShard (by trivial) row337Sharded_positive_0000) row337Sharded_positive_0096)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row337Sharded_vertex_0000) row337Sharded_vertex_0016) row337Sharded_vertex_0032) row337Sharded_vertex_0048) row337Sharded_vertex_0064) row337Sharded_vertex_0080)
  · exact (joinPacketShard (joinPacketShard (by trivial) row337Sharded_edge_0000) row337Sharded_edge_0048)
  · exact (joinPacketShard (joinPacketShard (by trivial) row337Sharded_cell_0000) row337Sharded_cell_0016)
end Favard.DualRows
