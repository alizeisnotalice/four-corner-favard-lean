import Favard.DualRowsShard314Positive000
import Favard.DualRowsShard314Vertex000
import Favard.DualRowsShard314Edge000
import Favard.DualRowsShard314Cell000

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row314Sharded_checked : Checked row314Sharded := by
  refine checked_packed_vertices_split row314Sharded row314Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (by trivial) row314Sharded_positive_0000)
  · exact (joinPacketShard (by trivial) row314Sharded_vertex_0000)
  · exact (joinPacketShard (by trivial) row314Sharded_edge_0000)
  · exact (joinPacketShard (by trivial) row314Sharded_cell_0000)
end Favard.DualRows
