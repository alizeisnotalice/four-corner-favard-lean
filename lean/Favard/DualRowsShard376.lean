import Favard.DualRowsShard376Positive000
import Favard.DualRowsShard376Positive001
import Favard.DualRowsShard376Vertex000
import Favard.DualRowsShard376Vertex001
import Favard.DualRowsShard376Vertex002
import Favard.DualRowsShard376Edge000
import Favard.DualRowsShard376Edge001
import Favard.DualRowsShard376Cell000

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row376Sharded_checked : Checked row376Sharded := by
  refine checked_packed_vertices_split row376Sharded row376Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (joinBlockShard (by trivial) row376Sharded_positive_0000) row376Sharded_positive_0096)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row376Sharded_vertex_0000) row376Sharded_vertex_0032) row376Sharded_vertex_0064)
  · exact (joinPacketShard (joinPacketShard (by trivial) row376Sharded_edge_0000) row376Sharded_edge_0048)
  · exact (joinPacketShard (by trivial) row376Sharded_cell_0000)
end Favard.DualRows
