import Favard.DualRowsShard267Positive000
import Favard.DualRowsShard267Vertex000
import Favard.DualRowsShard267Edge000
import Favard.DualRowsShard267Cell000

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row267Sharded_checked : Checked row267Sharded := by
  refine checked_packed_vertices_split row267Sharded row267Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (by trivial) row267Sharded_positive_0000)
  · exact (joinPacketShard (by trivial) row267Sharded_vertex_0000)
  · exact (joinPacketShard (by trivial) row267Sharded_edge_0000)
  · exact (joinPacketShard (by trivial) row267Sharded_cell_0000)
end Favard.DualRows
