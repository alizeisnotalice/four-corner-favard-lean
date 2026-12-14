import Favard.DualRowsShard371Positive000
import Favard.DualRowsShard371Positive001
import Favard.DualRowsShard371Vertex000
import Favard.DualRowsShard371Vertex001
import Favard.DualRowsShard371Vertex002
import Favard.DualRowsShard371Edge000
import Favard.DualRowsShard371Edge001
import Favard.DualRowsShard371Cell000

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row371Sharded_checked : Checked row371Sharded := by
  refine checked_packed_vertices_split row371Sharded row371Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (joinBlockShard (by trivial) row371Sharded_positive_0000) row371Sharded_positive_0096)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row371Sharded_vertex_0000) row371Sharded_vertex_0032) row371Sharded_vertex_0064)
  · exact (joinPacketShard (joinPacketShard (by trivial) row371Sharded_edge_0000) row371Sharded_edge_0048)
  · exact (joinPacketShard (by trivial) row371Sharded_cell_0000)
end Favard.DualRows
