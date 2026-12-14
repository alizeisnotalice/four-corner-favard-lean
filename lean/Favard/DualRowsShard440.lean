import Favard.DualRowsShard440Positive000
import Favard.DualRowsShard440Positive001
import Favard.DualRowsShard440Positive002
import Favard.DualRowsShard440Positive003
import Favard.DualRowsShard440Vertex000
import Favard.DualRowsShard440Vertex001
import Favard.DualRowsShard440Vertex002
import Favard.DualRowsShard440Vertex003
import Favard.DualRowsShard440Vertex004
import Favard.DualRowsShard440Vertex005
import Favard.DualRowsShard440Vertex006
import Favard.DualRowsShard440Vertex007
import Favard.DualRowsShard440Vertex008
import Favard.DualRowsShard440Vertex009
import Favard.DualRowsShard440Vertex010
import Favard.DualRowsShard440Vertex011
import Favard.DualRowsShard440Edge000
import Favard.DualRowsShard440Edge001
import Favard.DualRowsShard440Edge002
import Favard.DualRowsShard440Edge003
import Favard.DualRowsShard440Cell000
import Favard.DualRowsShard440Cell001
import Favard.DualRowsShard440Cell002

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row440Sharded_checked : Checked row440Sharded := by
  refine checked_packed_vertices_affine_split row440Sharded row440Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact (joinBlockShard (joinBlockShard (joinBlockShard (joinBlockShard (by trivial) row440Sharded_positive_0000) row440Sharded_positive_0096) row440Sharded_positive_0192) row440Sharded_positive_0288)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row440Sharded_vertex_0000) row440Sharded_vertex_0016) row440Sharded_vertex_0032) row440Sharded_vertex_0048) row440Sharded_vertex_0064) row440Sharded_vertex_0080) row440Sharded_vertex_0096) row440Sharded_vertex_0112) row440Sharded_vertex_0128) row440Sharded_vertex_0144) row440Sharded_vertex_0160) row440Sharded_vertex_0176)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row440Sharded_edge_0000) row440Sharded_edge_0048) row440Sharded_edge_0096) row440Sharded_edge_0144)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row440Sharded_cell_0000) row440Sharded_cell_0016) row440Sharded_cell_0032)
end Favard.DualRows
