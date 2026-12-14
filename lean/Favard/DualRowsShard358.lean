import Favard.DualRowsShard358Positive000
import Favard.DualRowsShard358Positive001
import Favard.DualRowsShard358Vertex000
import Favard.DualRowsShard358Vertex001
import Favard.DualRowsShard358Vertex002
import Favard.DualRowsShard358Edge000
import Favard.DualRowsShard358Edge001
import Favard.DualRowsShard358Cell000

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row358Sharded_checked : Checked row358Sharded := by
  refine checked_packed_vertices_split row358Sharded row358Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (joinBlockShard (by trivial) row358Sharded_positive_0000) row358Sharded_positive_0096)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row358Sharded_vertex_0000) row358Sharded_vertex_0032) row358Sharded_vertex_0064)
  · exact (joinPacketShard (joinPacketShard (by trivial) row358Sharded_edge_0000) row358Sharded_edge_0048)
  · exact (joinPacketShard (by trivial) row358Sharded_cell_0000)
end Favard.DualRows
