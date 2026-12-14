import Favard.DualRowsShard264Positive000
import Favard.DualRowsShard264Vertex000
import Favard.DualRowsShard264Edge000
import Favard.DualRowsShard264Cell000

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row264Sharded_checked : Checked row264Sharded := by
  refine checked_packed_vertices_split row264Sharded row264Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (by trivial) row264Sharded_positive_0000)
  · exact (joinPacketShard (by trivial) row264Sharded_vertex_0000)
  · exact (joinPacketShard (by trivial) row264Sharded_edge_0000)
  · exact (joinPacketShard (by trivial) row264Sharded_cell_0000)
end Favard.DualRows
