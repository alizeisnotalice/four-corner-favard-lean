import Favard.DualRowsShard343Positive000
import Favard.DualRowsShard343Positive001
import Favard.DualRowsShard343Vertex000
import Favard.DualRowsShard343Vertex001
import Favard.DualRowsShard343Vertex002
import Favard.DualRowsShard343Vertex003
import Favard.DualRowsShard343Vertex004
import Favard.DualRowsShard343Vertex005
import Favard.DualRowsShard343Edge000
import Favard.DualRowsShard343Edge001
import Favard.DualRowsShard343Cell000
import Favard.DualRowsShard343Cell001

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row343Sharded_checked : Checked row343Sharded := by
  refine checked_packed_vertices_split row343Sharded row343Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (joinBlockShard (by trivial) row343Sharded_positive_0000) row343Sharded_positive_0096)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row343Sharded_vertex_0000) row343Sharded_vertex_0016) row343Sharded_vertex_0032) row343Sharded_vertex_0048) row343Sharded_vertex_0064) row343Sharded_vertex_0080)
  · exact (joinPacketShard (joinPacketShard (by trivial) row343Sharded_edge_0000) row343Sharded_edge_0048)
  · exact (joinPacketShard (joinPacketShard (by trivial) row343Sharded_cell_0000) row343Sharded_cell_0016)
end Favard.DualRows
