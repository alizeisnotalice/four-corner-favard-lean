import Favard.DualRowsShard341Positive000
import Favard.DualRowsShard341Positive001
import Favard.DualRowsShard341Vertex000
import Favard.DualRowsShard341Vertex001
import Favard.DualRowsShard341Vertex002
import Favard.DualRowsShard341Vertex003
import Favard.DualRowsShard341Vertex004
import Favard.DualRowsShard341Vertex005
import Favard.DualRowsShard341Edge000
import Favard.DualRowsShard341Edge001
import Favard.DualRowsShard341Cell000
import Favard.DualRowsShard341Cell001

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row341Sharded_checked : Checked row341Sharded := by
  refine checked_packed_vertices_split row341Sharded row341Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (joinBlockShard (by trivial) row341Sharded_positive_0000) row341Sharded_positive_0096)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row341Sharded_vertex_0000) row341Sharded_vertex_0016) row341Sharded_vertex_0032) row341Sharded_vertex_0048) row341Sharded_vertex_0064) row341Sharded_vertex_0080)
  · exact (joinPacketShard (joinPacketShard (by trivial) row341Sharded_edge_0000) row341Sharded_edge_0048)
  · exact (joinPacketShard (joinPacketShard (by trivial) row341Sharded_cell_0000) row341Sharded_cell_0016)
end Favard.DualRows
