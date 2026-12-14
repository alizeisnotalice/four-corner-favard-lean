import Favard.DualRowsShard420Positive000
import Favard.DualRowsShard420Positive001
import Favard.DualRowsShard420Positive002
import Favard.DualRowsShard420Positive003
import Favard.DualRowsShard420Vertex000
import Favard.DualRowsShard420Vertex001
import Favard.DualRowsShard420Vertex002
import Favard.DualRowsShard420Vertex003
import Favard.DualRowsShard420Vertex004
import Favard.DualRowsShard420Vertex005
import Favard.DualRowsShard420Edge000
import Favard.DualRowsShard420Edge001
import Favard.DualRowsShard420Edge002
import Favard.DualRowsShard420Edge003
import Favard.DualRowsShard420Cell000
import Favard.DualRowsShard420Cell001

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row420Sharded_checked : Checked row420Sharded := by
  refine checked_packed_vertices_split row420Sharded row420Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (joinBlockShard (joinBlockShard (joinBlockShard (by trivial) row420Sharded_positive_0000) row420Sharded_positive_0096) row420Sharded_positive_0192) row420Sharded_positive_0288)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row420Sharded_vertex_0000) row420Sharded_vertex_0032) row420Sharded_vertex_0064) row420Sharded_vertex_0096) row420Sharded_vertex_0128) row420Sharded_vertex_0160)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row420Sharded_edge_0000) row420Sharded_edge_0048) row420Sharded_edge_0096) row420Sharded_edge_0144)
  · exact (joinPacketShard (joinPacketShard (by trivial) row420Sharded_cell_0000) row420Sharded_cell_0032)
end Favard.DualRows
