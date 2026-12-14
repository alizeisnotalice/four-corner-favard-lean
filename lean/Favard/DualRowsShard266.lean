import Favard.DualRowsShard266Positive000
import Favard.DualRowsShard266Vertex000
import Favard.DualRowsShard266Edge000
import Favard.DualRowsShard266Cell000

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row266Sharded_checked : Checked row266Sharded := by
  refine checked_packed_vertices_split row266Sharded row266Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (by trivial) row266Sharded_positive_0000)
  · exact (joinPacketShard (by trivial) row266Sharded_vertex_0000)
  · exact (joinPacketShard (by trivial) row266Sharded_edge_0000)
  · exact (joinPacketShard (by trivial) row266Sharded_cell_0000)
end Favard.DualRows
