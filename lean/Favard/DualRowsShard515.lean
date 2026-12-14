import Favard.DualRowsShard515Vertex000
import Favard.DualRowsShard515Vertex001
import Favard.DualRowsShard515Vertex002
import Favard.DualRowsShard515Vertex003
import Favard.DualRowsShard515Vertex004
import Favard.DualRowsShard515Vertex005
import Favard.DualRowsShard515Edge000
import Favard.DualRowsShard515Edge001
import Favard.DualRowsShard515Edge002
import Favard.DualRowsShard515Edge003
import Favard.DualRowsShard515Edge004
import Favard.DualRowsShard515Edge005
import Favard.DualRowsShard515Cell000
import Favard.DualRowsShard515Cell001

namespace Favard.DualRows
set_option maxRecDepth 100000
theorem row515Sharded_checked : Checked row515Sharded := by
  refine checked_packed_split_cells row515Sharded row515Vertices (by decide +kernel)
    (by decide +kernel) (by decide +kernel) ?_ ?_ ?_ ?_
  · exact checkedPos_fromPositiveLimbs row515Sharded (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · have ha (n : Nat) (e : Int) := vertexAffineVec_eq row515Sharded
      row515Vertices n e (by decide +kernel) (by decide +kernel) (by decide +kernel)
    change checkedPackets (fun n e => vertexVec row515Sharded row515Vertices n e) 184321 721
    simpa only [ha] using (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row515Sharded_vertex_0000) row515Sharded_vertex_0128) row515Sharded_vertex_0256) row515Sharded_vertex_0384) row515Sharded_vertex_0512) row515Sharded_vertex_0640)
  · exact (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (joinPacketShard (by trivial) row515Sharded_edge_0000) row515Sharded_edge_0128) row515Sharded_edge_0256) row515Sharded_edge_0384) row515Sharded_edge_0512) row515Sharded_edge_0640)
  · exact (joinPacketShard (joinPacketShard (by trivial) row515Sharded_cell_0000) row515Sharded_cell_0128)
end Favard.DualRows
