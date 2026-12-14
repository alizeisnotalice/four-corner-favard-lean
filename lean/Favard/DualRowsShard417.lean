import Favard.DualRowsShard417Positive000
import Favard.DualRowsShard417Positive001
import Favard.DualRowsShard417Positive002
import Favard.DualRowsShard417Positive003
import Favard.DualRowsShard417Vertex000
import Favard.DualRowsShard417Vertex001
import Favard.DualRowsShard417Vertex002
import Favard.DualRowsShard417Vertex003
import Favard.DualRowsShard417Vertex004
import Favard.DualRowsShard417Vertex005
import Favard.DualRowsShard417Vertex006
import Favard.DualRowsShard417Vertex007
import Favard.DualRowsShard417Vertex008
import Favard.DualRowsShard417Vertex009
import Favard.DualRowsShard417Vertex010
import Favard.DualRowsShard417Vertex011
import Favard.DualRowsShard417Edge000
import Favard.DualRowsShard417Edge001
import Favard.DualRowsShard417Edge002
import Favard.DualRowsShard417Edge003
import Favard.DualRowsShard417Cell000
import Favard.DualRowsShard417Cell001
import Favard.DualRowsShard417Cell002

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row417Sharded_checked : Checked row417Sharded := by
  refine checked_packed_vertices_split row417Sharded row417Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (joinBlockShard (joinBlockShard (joinBlockShard (by trivial) row417Sharded_positive_0000) row417Sharded_positive_0096) row417Sharded_positive_0192) row417Sharded_positive_0288)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row417Sharded_vertex_0000) row417Sharded_vertex_0016) row417Sharded_vertex_0032) row417Sharded_vertex_0048) row417Sharded_vertex_0064) row417Sharded_vertex_0080) row417Sharded_vertex_0096) row417Sharded_vertex_0112) row417Sharded_vertex_0128) row417Sharded_vertex_0144) row417Sharded_vertex_0160) row417Sharded_vertex_0176)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row417Sharded_edge_0000) row417Sharded_edge_0048) row417Sharded_edge_0096) row417Sharded_edge_0144)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row417Sharded_cell_0000) row417Sharded_cell_0016) row417Sharded_cell_0032)
end Favard.DualRows
