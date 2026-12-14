import Favard.DualRowsShard516Vertex000
import Favard.DualRowsShard516Vertex001
import Favard.DualRowsShard516Vertex002
import Favard.DualRowsShard516Vertex003
import Favard.DualRowsShard516Vertex004
import Favard.DualRowsShard516Vertex005
import Favard.DualRowsShard516Edge000
import Favard.DualRowsShard516Edge001
import Favard.DualRowsShard516Edge002
import Favard.DualRowsShard516Edge003
import Favard.DualRowsShard516Edge004
import Favard.DualRowsShard516Edge005
import Favard.DualRowsShard516Cell000
import Favard.DualRowsShard516Cell001

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row516Sharded_checked : Checked row516Sharded := by
  refine checked_packed_split_cells row516Sharded row516Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact checkedPos_fromPositiveLimbs row516Sharded (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · have ha (n : Nat) (e : Int) := vertexAffineVec_eq row516Sharded
      row516Vertices n e (by decide +kernel) (by decide +kernel) (by decide +kernel)
    change checkedPackets (fun n e => vertexVec row516Sharded row516Vertices n e) 184321 721
    simpa only [ha] using (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row516Sharded_vertex_0000) row516Sharded_vertex_0128) row516Sharded_vertex_0256) row516Sharded_vertex_0384) row516Sharded_vertex_0512) row516Sharded_vertex_0640)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row516Sharded_edge_0000) row516Sharded_edge_0128) row516Sharded_edge_0256) row516Sharded_edge_0384) row516Sharded_edge_0512) row516Sharded_edge_0640)
  · exact (joinPacketShard (joinPacketShard (by trivial) row516Sharded_cell_0000) row516Sharded_cell_0128)
end Favard.DualRows
