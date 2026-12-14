import Favard.DualRowsShard347Positive000
import Favard.DualRowsShard347Positive001
import Favard.DualRowsShard347Vertex000
import Favard.DualRowsShard347Vertex001
import Favard.DualRowsShard347Vertex002
import Favard.DualRowsShard347Vertex003
import Favard.DualRowsShard347Vertex004
import Favard.DualRowsShard347Vertex005
import Favard.DualRowsShard347Edge000
import Favard.DualRowsShard347Edge001
import Favard.DualRowsShard347Cell000
import Favard.DualRowsShard347Cell001

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row347Sharded_checked : Checked row347Sharded := by
  refine checked_packed_vertices_split row347Sharded row347Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (joinBlockShard (by trivial) row347Sharded_positive_0000) row347Sharded_positive_0096)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row347Sharded_vertex_0000) row347Sharded_vertex_0016) row347Sharded_vertex_0032) row347Sharded_vertex_0048) row347Sharded_vertex_0064) row347Sharded_vertex_0080)
  · exact (joinPacketShard (joinPacketShard (by trivial) row347Sharded_edge_0000) row347Sharded_edge_0048)
  · exact (joinPacketShard (joinPacketShard (by trivial) row347Sharded_cell_0000) row347Sharded_cell_0016)
end Favard.DualRows
