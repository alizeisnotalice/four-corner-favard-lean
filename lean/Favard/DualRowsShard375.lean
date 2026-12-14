import Favard.DualRowsShard375Positive000
import Favard.DualRowsShard375Positive001
import Favard.DualRowsShard375Vertex000
import Favard.DualRowsShard375Vertex001
import Favard.DualRowsShard375Vertex002
import Favard.DualRowsShard375Edge000
import Favard.DualRowsShard375Edge001
import Favard.DualRowsShard375Cell000

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row375Sharded_checked : Checked row375Sharded := by
  refine checked_packed_vertices_split row375Sharded row375Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (joinBlockShard (by trivial) row375Sharded_positive_0000) row375Sharded_positive_0096)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row375Sharded_vertex_0000) row375Sharded_vertex_0032) row375Sharded_vertex_0064)
  · exact (joinPacketShard (joinPacketShard (by trivial) row375Sharded_edge_0000) row375Sharded_edge_0048)
  · exact (joinPacketShard (by trivial) row375Sharded_cell_0000)
end Favard.DualRows
