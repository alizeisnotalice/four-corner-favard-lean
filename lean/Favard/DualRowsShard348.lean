import Favard.DualRowsShard348Positive000
import Favard.DualRowsShard348Positive001
import Favard.DualRowsShard348Vertex000
import Favard.DualRowsShard348Vertex001
import Favard.DualRowsShard348Vertex002
import Favard.DualRowsShard348Vertex003
import Favard.DualRowsShard348Vertex004
import Favard.DualRowsShard348Vertex005
import Favard.DualRowsShard348Edge000
import Favard.DualRowsShard348Edge001
import Favard.DualRowsShard348Cell000
import Favard.DualRowsShard348Cell001

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row348Sharded_checked : Checked row348Sharded := by
  refine checked_packed_vertices_split row348Sharded row348Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (joinBlockShard (by trivial) row348Sharded_positive_0000) row348Sharded_positive_0096)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row348Sharded_vertex_0000) row348Sharded_vertex_0016) row348Sharded_vertex_0032) row348Sharded_vertex_0048) row348Sharded_vertex_0064) row348Sharded_vertex_0080)
  · exact (joinPacketShard (joinPacketShard (by trivial) row348Sharded_edge_0000) row348Sharded_edge_0048)
  · exact (joinPacketShard (joinPacketShard (by trivial) row348Sharded_cell_0000) row348Sharded_cell_0016)
end Favard.DualRows
