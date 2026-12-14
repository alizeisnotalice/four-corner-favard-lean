import Favard.DualRowsShard364Positive000
import Favard.DualRowsShard364Positive001
import Favard.DualRowsShard364Vertex000
import Favard.DualRowsShard364Vertex001
import Favard.DualRowsShard364Vertex002
import Favard.DualRowsShard364Edge000
import Favard.DualRowsShard364Edge001
import Favard.DualRowsShard364Cell000

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row364Sharded_checked : Checked row364Sharded := by
  refine checked_packed_vertices_split row364Sharded row364Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (joinBlockShard (by trivial) row364Sharded_positive_0000) row364Sharded_positive_0096)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row364Sharded_vertex_0000) row364Sharded_vertex_0032) row364Sharded_vertex_0064)
  · exact (joinPacketShard (joinPacketShard (by trivial) row364Sharded_edge_0000) row364Sharded_edge_0048)
  · exact (joinPacketShard (by trivial) row364Sharded_cell_0000)
end Favard.DualRows
