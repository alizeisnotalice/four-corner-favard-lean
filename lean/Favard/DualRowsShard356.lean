import Favard.DualRowsShard356Positive000
import Favard.DualRowsShard356Positive001
import Favard.DualRowsShard356Vertex000
import Favard.DualRowsShard356Vertex001
import Favard.DualRowsShard356Vertex002
import Favard.DualRowsShard356Edge000
import Favard.DualRowsShard356Edge001
import Favard.DualRowsShard356Cell000

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row356Sharded_checked : Checked row356Sharded := by
  refine checked_packed_vertices_split row356Sharded row356Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (joinBlockShard (by trivial) row356Sharded_positive_0000) row356Sharded_positive_0096)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row356Sharded_vertex_0000) row356Sharded_vertex_0032) row356Sharded_vertex_0064)
  · exact (joinPacketShard (joinPacketShard (by trivial) row356Sharded_edge_0000) row356Sharded_edge_0048)
  · exact (joinPacketShard (by trivial) row356Sharded_cell_0000)
end Favard.DualRows
