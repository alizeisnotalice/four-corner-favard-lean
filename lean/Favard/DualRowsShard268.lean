import Favard.DualRowsShard268Positive000
import Favard.DualRowsShard268Vertex000
import Favard.DualRowsShard268Edge000
import Favard.DualRowsShard268Cell000

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row268Sharded_checked : Checked row268Sharded := by
  refine checked_packed_vertices_split row268Sharded row268Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (by trivial) row268Sharded_positive_0000)
  · exact (joinPacketShard (by trivial) row268Sharded_vertex_0000)
  · exact (joinPacketShard (by trivial) row268Sharded_edge_0000)
  · exact (joinPacketShard (by trivial) row268Sharded_cell_0000)
end Favard.DualRows
