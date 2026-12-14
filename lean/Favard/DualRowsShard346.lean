import Favard.DualRowsShard346Positive000
import Favard.DualRowsShard346Positive001
import Favard.DualRowsShard346Vertex000
import Favard.DualRowsShard346Vertex001
import Favard.DualRowsShard346Vertex002
import Favard.DualRowsShard346Vertex003
import Favard.DualRowsShard346Vertex004
import Favard.DualRowsShard346Vertex005
import Favard.DualRowsShard346Edge000
import Favard.DualRowsShard346Edge001
import Favard.DualRowsShard346Cell000
import Favard.DualRowsShard346Cell001

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row346Sharded_checked : Checked row346Sharded := by
  refine checked_packed_vertices_split row346Sharded row346Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (joinBlockShard (by trivial) row346Sharded_positive_0000) row346Sharded_positive_0096)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row346Sharded_vertex_0000) row346Sharded_vertex_0016) row346Sharded_vertex_0032) row346Sharded_vertex_0048) row346Sharded_vertex_0064) row346Sharded_vertex_0080)
  · exact (joinPacketShard (joinPacketShard (by trivial) row346Sharded_edge_0000) row346Sharded_edge_0048)
  · exact (joinPacketShard (joinPacketShard (by trivial) row346Sharded_cell_0000) row346Sharded_cell_0016)
end Favard.DualRows
