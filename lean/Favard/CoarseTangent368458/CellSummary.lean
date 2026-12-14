import Favard.CoarseTangent368458.AppendPackets
import Favard.CoarseTangent368458.Cell0000
import Favard.CoarseTangent368458.Cell0024
import Favard.CoarseTangent368458.Cell0048
import Favard.CoarseTangent368458.Cell0072
import Favard.CoarseTangent368458.Cell0096
import Favard.CoarseTangent368458.Cell0120
import Favard.CoarseTangent368458.Cell0144
import Favard.CoarseTangent368458.Cell0168
import Favard.CoarseTangent368458.Cell0192
import Favard.CoarseTangent368458.Cell0216
import Favard.CoarseTangent368458.Cell0240
import Favard.CoarseTangent368458.Cell0264
import Favard.CoarseTangent368458.Cell0288
import Favard.CoarseTangent368458.Cell0312
import Favard.CoarseTangent368458.Cell0336
import Favard.CoarseTangent368458.Cell0360
import Favard.CoarseTangent368458.Cell0384
import Favard.CoarseTangent368458.Cell0408
import Favard.CoarseTangent368458.Cell0432
import Favard.CoarseTangent368458.Cell0456
import Favard.CoarseTangent368458.Cell0480
import Favard.CoarseTangent368458.Cell0504
import Favard.CoarseTangent368458.Cell0528
import Favard.CoarseTangent368458.Cell0552
import Favard.CoarseTangent368458.Cell0576
import Favard.CoarseTangent368458.Cell0600
import Favard.CoarseTangent368458.Cell0624
import Favard.CoarseTangent368458.Cell0648
import Favard.CoarseTangent368458.Cell0672
import Favard.CoarseTangent368458.Cell0696
import Favard.CoarseTangent368458.Cell0720
import Favard.CoarseTangent368458.Cell0744
import Favard.CoarseTangent368458.Cell0768
import Favard.CoarseTangent368458.Cell0792
import Favard.CoarseTangent368458.Cell0816
import Favard.CoarseTangent368458.Cell0840
import Favard.CoarseTangent368458.Cell0864
import Favard.CoarseTangent368458.Cell0888
import Favard.CoarseTangent368458.Cell0912
import Favard.CoarseTangent368458.Cell0936
import Favard.CoarseTangent368458.Cell0960
import Favard.CoarseTangent368458.Cell0984
import Favard.CoarseTangent368458.Cell1008
import Favard.CoarseTangent368458.Cell1032
import Favard.CoarseTangent368458.Cell1056
import Favard.CoarseTangent368458.Cell1080
import Favard.CoarseTangent368458.Cell1104
import Favard.CoarseTangent368458.Cell1128
import Favard.CoarseTangent368458.Cell1152
import Favard.CoarseTangent368458.Cell1176
import Favard.CoarseTangent368458.Cell1200
import Favard.CoarseTangent368458.Cell1224
import Favard.CoarseTangent368458.Cell1248
import Favard.CoarseTangent368458.Cell1272
import Favard.CoarseTangent368458.Cell1296
import Favard.CoarseTangent368458.Cell1320
import Favard.CoarseTangent368458.Cell1344
import Favard.CoarseTangent368458.Cell1368
import Favard.CoarseTangent368458.Cell1392
import Favard.CoarseTangent368458.Cell1416
import Favard.CoarseTangent368458.Cell1440
import Favard.CoarseTangent368458.Cell1464
import Favard.CoarseTangent368458.Cell1488
import Favard.CoarseTangent368458.Cell1512
import Favard.CoarseTangent368458.Cell1536
import Favard.CoarseTangent368458.Cell1560
import Favard.CoarseTangent368458.Cell1584
import Favard.CoarseTangent368458.Cell1608
import Favard.CoarseTangent368458.Cell1632
import Favard.CoarseTangent368458.Cell1656
import Favard.CoarseTangent368458.Cell1680
import Favard.CoarseTangent368458.Cell1704
import Favard.CoarseTangent368458.Cell1728
import Favard.CoarseTangent368458.Cell1752
import Favard.CoarseTangent368458.Cell1776
import Favard.CoarseTangent368458.Cell1800
import Favard.CoarseTangent368458.Cell1824
import Favard.CoarseTangent368458.Cell1848
import Favard.CoarseTangent368458.Cell1872
import Favard.CoarseTangent368458.Cell1896
namespace Favard.CoarseTangent368458
open DualRows DualPower17 PackedLanes Set MeasureTheory
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private theorem cellPart0 : PacketProofs (fun k => tangentCellPacketOK row low high bound 128 (128*k) = true) 24 := by
  refine ⟨?_, cell23⟩
  refine ⟨?_, cell22⟩
  refine ⟨?_, cell21⟩
  refine ⟨?_, cell20⟩
  refine ⟨?_, cell19⟩
  refine ⟨?_, cell18⟩
  refine ⟨?_, cell17⟩
  refine ⟨?_, cell16⟩
  refine ⟨?_, cell15⟩
  refine ⟨?_, cell14⟩
  refine ⟨?_, cell13⟩
  refine ⟨?_, cell12⟩
  refine ⟨?_, cell11⟩
  refine ⟨?_, cell10⟩
  refine ⟨?_, cell9⟩
  refine ⟨?_, cell8⟩
  refine ⟨?_, cell7⟩
  refine ⟨?_, cell6⟩
  refine ⟨?_, cell5⟩
  refine ⟨?_, cell4⟩
  refine ⟨?_, cell3⟩
  refine ⟨?_, cell2⟩
  refine ⟨?_, cell1⟩
  refine ⟨?_, cell0⟩
  trivial
private theorem cellPart24 : PacketProofs (fun k => tangentCellPacketOK row low high bound 128 (128*(24+k)) = true) 24 := by
  refine ⟨?_, cell47⟩
  refine ⟨?_, cell46⟩
  refine ⟨?_, cell45⟩
  refine ⟨?_, cell44⟩
  refine ⟨?_, cell43⟩
  refine ⟨?_, cell42⟩
  refine ⟨?_, cell41⟩
  refine ⟨?_, cell40⟩
  refine ⟨?_, cell39⟩
  refine ⟨?_, cell38⟩
  refine ⟨?_, cell37⟩
  refine ⟨?_, cell36⟩
  refine ⟨?_, cell35⟩
  refine ⟨?_, cell34⟩
  refine ⟨?_, cell33⟩
  refine ⟨?_, cell32⟩
  refine ⟨?_, cell31⟩
  refine ⟨?_, cell30⟩
  refine ⟨?_, cell29⟩
  refine ⟨?_, cell28⟩
  refine ⟨?_, cell27⟩
  refine ⟨?_, cell26⟩
  refine ⟨?_, cell25⟩
  refine ⟨?_, cell24⟩
  trivial
private theorem cellPart48 : PacketProofs (fun k => tangentCellPacketOK row low high bound 128 (128*(48+k)) = true) 24 := by
  refine ⟨?_, cell71⟩
  refine ⟨?_, cell70⟩
  refine ⟨?_, cell69⟩
  refine ⟨?_, cell68⟩
  refine ⟨?_, cell67⟩
  refine ⟨?_, cell66⟩
  refine ⟨?_, cell65⟩
  refine ⟨?_, cell64⟩
  refine ⟨?_, cell63⟩
  refine ⟨?_, cell62⟩
  refine ⟨?_, cell61⟩
  refine ⟨?_, cell60⟩
  refine ⟨?_, cell59⟩
  refine ⟨?_, cell58⟩
  refine ⟨?_, cell57⟩
  refine ⟨?_, cell56⟩
  refine ⟨?_, cell55⟩
  refine ⟨?_, cell54⟩
  refine ⟨?_, cell53⟩
  refine ⟨?_, cell52⟩
  refine ⟨?_, cell51⟩
  refine ⟨?_, cell50⟩
  refine ⟨?_, cell49⟩
  refine ⟨?_, cell48⟩
  trivial
private theorem cellPart72 : PacketProofs (fun k => tangentCellPacketOK row low high bound 128 (128*(72+k)) = true) 24 := by
  refine ⟨?_, cell95⟩
  refine ⟨?_, cell94⟩
  refine ⟨?_, cell93⟩
  refine ⟨?_, cell92⟩
  refine ⟨?_, cell91⟩
  refine ⟨?_, cell90⟩
  refine ⟨?_, cell89⟩
  refine ⟨?_, cell88⟩
  refine ⟨?_, cell87⟩
  refine ⟨?_, cell86⟩
  refine ⟨?_, cell85⟩
  refine ⟨?_, cell84⟩
  refine ⟨?_, cell83⟩
  refine ⟨?_, cell82⟩
  refine ⟨?_, cell81⟩
  refine ⟨?_, cell80⟩
  refine ⟨?_, cell79⟩
  refine ⟨?_, cell78⟩
  refine ⟨?_, cell77⟩
  refine ⟨?_, cell76⟩
  refine ⟨?_, cell75⟩
  refine ⟨?_, cell74⟩
  refine ⟨?_, cell73⟩
  refine ⟨?_, cell72⟩
  trivial
private theorem cellPart96 : PacketProofs (fun k => tangentCellPacketOK row low high bound 128 (128*(96+k)) = true) 24 := by
  refine ⟨?_, cell119⟩
  refine ⟨?_, cell118⟩
  refine ⟨?_, cell117⟩
  refine ⟨?_, cell116⟩
  refine ⟨?_, cell115⟩
  refine ⟨?_, cell114⟩
  refine ⟨?_, cell113⟩
  refine ⟨?_, cell112⟩
  refine ⟨?_, cell111⟩
  refine ⟨?_, cell110⟩
  refine ⟨?_, cell109⟩
  refine ⟨?_, cell108⟩
  refine ⟨?_, cell107⟩
  refine ⟨?_, cell106⟩
  refine ⟨?_, cell105⟩
  refine ⟨?_, cell104⟩
  refine ⟨?_, cell103⟩
  refine ⟨?_, cell102⟩
  refine ⟨?_, cell101⟩
  refine ⟨?_, cell100⟩
  refine ⟨?_, cell99⟩
  refine ⟨?_, cell98⟩
  refine ⟨?_, cell97⟩
  refine ⟨?_, cell96⟩
  trivial
private theorem cellPart120 : PacketProofs (fun k => tangentCellPacketOK row low high bound 128 (128*(120+k)) = true) 24 := by
  refine ⟨?_, cell143⟩
  refine ⟨?_, cell142⟩
  refine ⟨?_, cell141⟩
  refine ⟨?_, cell140⟩
  refine ⟨?_, cell139⟩
  refine ⟨?_, cell138⟩
  refine ⟨?_, cell137⟩
  refine ⟨?_, cell136⟩
  refine ⟨?_, cell135⟩
  refine ⟨?_, cell134⟩
  refine ⟨?_, cell133⟩
  refine ⟨?_, cell132⟩
  refine ⟨?_, cell131⟩
  refine ⟨?_, cell130⟩
  refine ⟨?_, cell129⟩
  refine ⟨?_, cell128⟩
  refine ⟨?_, cell127⟩
  refine ⟨?_, cell126⟩
  refine ⟨?_, cell125⟩
  refine ⟨?_, cell124⟩
  refine ⟨?_, cell123⟩
  refine ⟨?_, cell122⟩
  refine ⟨?_, cell121⟩
  refine ⟨?_, cell120⟩
  trivial
private theorem cellPart144 : PacketProofs (fun k => tangentCellPacketOK row low high bound 128 (128*(144+k)) = true) 24 := by
  refine ⟨?_, cell167⟩
  refine ⟨?_, cell166⟩
  refine ⟨?_, cell165⟩
  refine ⟨?_, cell164⟩
  refine ⟨?_, cell163⟩
  refine ⟨?_, cell162⟩
  refine ⟨?_, cell161⟩
  refine ⟨?_, cell160⟩
  refine ⟨?_, cell159⟩
  refine ⟨?_, cell158⟩
  refine ⟨?_, cell157⟩
  refine ⟨?_, cell156⟩
  refine ⟨?_, cell155⟩
  refine ⟨?_, cell154⟩
  refine ⟨?_, cell153⟩
  refine ⟨?_, cell152⟩
  refine ⟨?_, cell151⟩
  refine ⟨?_, cell150⟩
  refine ⟨?_, cell149⟩
  refine ⟨?_, cell148⟩
  refine ⟨?_, cell147⟩
  refine ⟨?_, cell146⟩
  refine ⟨?_, cell145⟩
  refine ⟨?_, cell144⟩
  trivial
private theorem cellPart168 : PacketProofs (fun k => tangentCellPacketOK row low high bound 128 (128*(168+k)) = true) 24 := by
  refine ⟨?_, cell191⟩
  refine ⟨?_, cell190⟩
  refine ⟨?_, cell189⟩
  refine ⟨?_, cell188⟩
  refine ⟨?_, cell187⟩
  refine ⟨?_, cell186⟩
  refine ⟨?_, cell185⟩
  refine ⟨?_, cell184⟩
  refine ⟨?_, cell183⟩
  refine ⟨?_, cell182⟩
  refine ⟨?_, cell181⟩
  refine ⟨?_, cell180⟩
  refine ⟨?_, cell179⟩
  refine ⟨?_, cell178⟩
  refine ⟨?_, cell177⟩
  refine ⟨?_, cell176⟩
  refine ⟨?_, cell175⟩
  refine ⟨?_, cell174⟩
  refine ⟨?_, cell173⟩
  refine ⟨?_, cell172⟩
  refine ⟨?_, cell171⟩
  refine ⟨?_, cell170⟩
  refine ⟨?_, cell169⟩
  refine ⟨?_, cell168⟩
  trivial
private theorem cellPart192 : PacketProofs (fun k => tangentCellPacketOK row low high bound 128 (128*(192+k)) = true) 24 := by
  refine ⟨?_, cell215⟩
  refine ⟨?_, cell214⟩
  refine ⟨?_, cell213⟩
  refine ⟨?_, cell212⟩
  refine ⟨?_, cell211⟩
  refine ⟨?_, cell210⟩
  refine ⟨?_, cell209⟩
  refine ⟨?_, cell208⟩
  refine ⟨?_, cell207⟩
  refine ⟨?_, cell206⟩
  refine ⟨?_, cell205⟩
  refine ⟨?_, cell204⟩
  refine ⟨?_, cell203⟩
  refine ⟨?_, cell202⟩
  refine ⟨?_, cell201⟩
  refine ⟨?_, cell200⟩
  refine ⟨?_, cell199⟩
  refine ⟨?_, cell198⟩
  refine ⟨?_, cell197⟩
  refine ⟨?_, cell196⟩
  refine ⟨?_, cell195⟩
  refine ⟨?_, cell194⟩
  refine ⟨?_, cell193⟩
  refine ⟨?_, cell192⟩
  trivial
private theorem cellPart216 : PacketProofs (fun k => tangentCellPacketOK row low high bound 128 (128*(216+k)) = true) 24 := by
  refine ⟨?_, cell239⟩
  refine ⟨?_, cell238⟩
  refine ⟨?_, cell237⟩
  refine ⟨?_, cell236⟩
  refine ⟨?_, cell235⟩
  refine ⟨?_, cell234⟩
  refine ⟨?_, cell233⟩
  refine ⟨?_, cell232⟩
  refine ⟨?_, cell231⟩
  refine ⟨?_, cell230⟩
  refine ⟨?_, cell229⟩
  refine ⟨?_, cell228⟩
  refine ⟨?_, cell227⟩
  refine ⟨?_, cell226⟩
  refine ⟨?_, cell225⟩
  refine ⟨?_, cell224⟩
  refine ⟨?_, cell223⟩
  refine ⟨?_, cell222⟩
  refine ⟨?_, cell221⟩
  refine ⟨?_, cell220⟩
  refine ⟨?_, cell219⟩
  refine ⟨?_, cell218⟩
  refine ⟨?_, cell217⟩
  refine ⟨?_, cell216⟩
  trivial
private theorem cellPart240 : PacketProofs (fun k => tangentCellPacketOK row low high bound 128 (128*(240+k)) = true) 24 := by
  refine ⟨?_, cell263⟩
  refine ⟨?_, cell262⟩
  refine ⟨?_, cell261⟩
  refine ⟨?_, cell260⟩
  refine ⟨?_, cell259⟩
  refine ⟨?_, cell258⟩
  refine ⟨?_, cell257⟩
  refine ⟨?_, cell256⟩
  refine ⟨?_, cell255⟩
  refine ⟨?_, cell254⟩
  refine ⟨?_, cell253⟩
  refine ⟨?_, cell252⟩
  refine ⟨?_, cell251⟩
  refine ⟨?_, cell250⟩
  refine ⟨?_, cell249⟩
  refine ⟨?_, cell248⟩
  refine ⟨?_, cell247⟩
  refine ⟨?_, cell246⟩
  refine ⟨?_, cell245⟩
  refine ⟨?_, cell244⟩
  refine ⟨?_, cell243⟩
  refine ⟨?_, cell242⟩
  refine ⟨?_, cell241⟩
  refine ⟨?_, cell240⟩
  trivial
private theorem cellPart264 : PacketProofs (fun k => tangentCellPacketOK row low high bound 128 (128*(264+k)) = true) 24 := by
  refine ⟨?_, cell287⟩
  refine ⟨?_, cell286⟩
  refine ⟨?_, cell285⟩
  refine ⟨?_, cell284⟩
  refine ⟨?_, cell283⟩
  refine ⟨?_, cell282⟩
  refine ⟨?_, cell281⟩
  refine ⟨?_, cell280⟩
  refine ⟨?_, cell279⟩
  refine ⟨?_, cell278⟩
  refine ⟨?_, cell277⟩
  refine ⟨?_, cell276⟩
  refine ⟨?_, cell275⟩
  refine ⟨?_, cell274⟩
  refine ⟨?_, cell273⟩
  refine ⟨?_, cell272⟩
  refine ⟨?_, cell271⟩
  refine ⟨?_, cell270⟩
  refine ⟨?_, cell269⟩
  refine ⟨?_, cell268⟩
  refine ⟨?_, cell267⟩
  refine ⟨?_, cell266⟩
  refine ⟨?_, cell265⟩
  refine ⟨?_, cell264⟩
  trivial
private theorem cellPart288 : PacketProofs (fun k => tangentCellPacketOK row low high bound 128 (128*(288+k)) = true) 24 := by
  refine ⟨?_, cell311⟩
  refine ⟨?_, cell310⟩
  refine ⟨?_, cell309⟩
  refine ⟨?_, cell308⟩
  refine ⟨?_, cell307⟩
  refine ⟨?_, cell306⟩
  refine ⟨?_, cell305⟩
  refine ⟨?_, cell304⟩
  refine ⟨?_, cell303⟩
  refine ⟨?_, cell302⟩
  refine ⟨?_, cell301⟩
  refine ⟨?_, cell300⟩
  refine ⟨?_, cell299⟩
  refine ⟨?_, cell298⟩
  refine ⟨?_, cell297⟩
  refine ⟨?_, cell296⟩
  refine ⟨?_, cell295⟩
  refine ⟨?_, cell294⟩
  refine ⟨?_, cell293⟩
  refine ⟨?_, cell292⟩
  refine ⟨?_, cell291⟩
  refine ⟨?_, cell290⟩
  refine ⟨?_, cell289⟩
  refine ⟨?_, cell288⟩
  trivial
private theorem cellPart312 : PacketProofs (fun k => tangentCellPacketOK row low high bound 128 (128*(312+k)) = true) 24 := by
  refine ⟨?_, cell335⟩
  refine ⟨?_, cell334⟩
  refine ⟨?_, cell333⟩
  refine ⟨?_, cell332⟩
  refine ⟨?_, cell331⟩
  refine ⟨?_, cell330⟩
  refine ⟨?_, cell329⟩
  refine ⟨?_, cell328⟩
  refine ⟨?_, cell327⟩
  refine ⟨?_, cell326⟩
  refine ⟨?_, cell325⟩
  refine ⟨?_, cell324⟩
  refine ⟨?_, cell323⟩
  refine ⟨?_, cell322⟩
  refine ⟨?_, cell321⟩
  refine ⟨?_, cell320⟩
  refine ⟨?_, cell319⟩
  refine ⟨?_, cell318⟩
  refine ⟨?_, cell317⟩
  refine ⟨?_, cell316⟩
  refine ⟨?_, cell315⟩
  refine ⟨?_, cell314⟩
  refine ⟨?_, cell313⟩
  refine ⟨?_, cell312⟩
  trivial
private theorem cellPart336 : PacketProofs (fun k => tangentCellPacketOK row low high bound 128 (128*(336+k)) = true) 24 := by
  refine ⟨?_, cell359⟩
  refine ⟨?_, cell358⟩
  refine ⟨?_, cell357⟩
  refine ⟨?_, cell356⟩
  refine ⟨?_, cell355⟩
  refine ⟨?_, cell354⟩
  refine ⟨?_, cell353⟩
  refine ⟨?_, cell352⟩
  refine ⟨?_, cell351⟩
  refine ⟨?_, cell350⟩
  refine ⟨?_, cell349⟩
  refine ⟨?_, cell348⟩
  refine ⟨?_, cell347⟩
  refine ⟨?_, cell346⟩
  refine ⟨?_, cell345⟩
  refine ⟨?_, cell344⟩
  refine ⟨?_, cell343⟩
  refine ⟨?_, cell342⟩
  refine ⟨?_, cell341⟩
  refine ⟨?_, cell340⟩
  refine ⟨?_, cell339⟩
  refine ⟨?_, cell338⟩
  refine ⟨?_, cell337⟩
  refine ⟨?_, cell336⟩
  trivial
private theorem cellPart360 : PacketProofs (fun k => tangentCellPacketOK row low high bound 128 (128*(360+k)) = true) 24 := by
  refine ⟨?_, cell383⟩
  refine ⟨?_, cell382⟩
  refine ⟨?_, cell381⟩
  refine ⟨?_, cell380⟩
  refine ⟨?_, cell379⟩
  refine ⟨?_, cell378⟩
  refine ⟨?_, cell377⟩
  refine ⟨?_, cell376⟩
  refine ⟨?_, cell375⟩
  refine ⟨?_, cell374⟩
  refine ⟨?_, cell373⟩
  refine ⟨?_, cell372⟩
  refine ⟨?_, cell371⟩
  refine ⟨?_, cell370⟩
  refine ⟨?_, cell369⟩
  refine ⟨?_, cell368⟩
  refine ⟨?_, cell367⟩
  refine ⟨?_, cell366⟩
  refine ⟨?_, cell365⟩
  refine ⟨?_, cell364⟩
  refine ⟨?_, cell363⟩
  refine ⟨?_, cell362⟩
  refine ⟨?_, cell361⟩
  refine ⟨?_, cell360⟩
  trivial
private theorem cellPart384 : PacketProofs (fun k => tangentCellPacketOK row low high bound 128 (128*(384+k)) = true) 24 := by
  refine ⟨?_, cell407⟩
  refine ⟨?_, cell406⟩
  refine ⟨?_, cell405⟩
  refine ⟨?_, cell404⟩
  refine ⟨?_, cell403⟩
  refine ⟨?_, cell402⟩
  refine ⟨?_, cell401⟩
  refine ⟨?_, cell400⟩
  refine ⟨?_, cell399⟩
  refine ⟨?_, cell398⟩
  refine ⟨?_, cell397⟩
  refine ⟨?_, cell396⟩
  refine ⟨?_, cell395⟩
  refine ⟨?_, cell394⟩
  refine ⟨?_, cell393⟩
  refine ⟨?_, cell392⟩
  refine ⟨?_, cell391⟩
  refine ⟨?_, cell390⟩
  refine ⟨?_, cell389⟩
  refine ⟨?_, cell388⟩
  refine ⟨?_, cell387⟩
  refine ⟨?_, cell386⟩
  refine ⟨?_, cell385⟩
  refine ⟨?_, cell384⟩
  trivial
private theorem cellPart408 : PacketProofs (fun k => tangentCellPacketOK row low high bound 128 (128*(408+k)) = true) 24 := by
  refine ⟨?_, cell431⟩
  refine ⟨?_, cell430⟩
  refine ⟨?_, cell429⟩
  refine ⟨?_, cell428⟩
  refine ⟨?_, cell427⟩
  refine ⟨?_, cell426⟩
  refine ⟨?_, cell425⟩
  refine ⟨?_, cell424⟩
  refine ⟨?_, cell423⟩
  refine ⟨?_, cell422⟩
  refine ⟨?_, cell421⟩
  refine ⟨?_, cell420⟩
  refine ⟨?_, cell419⟩
  refine ⟨?_, cell418⟩
  refine ⟨?_, cell417⟩
  refine ⟨?_, cell416⟩
  refine ⟨?_, cell415⟩
  refine ⟨?_, cell414⟩
  refine ⟨?_, cell413⟩
  refine ⟨?_, cell412⟩
  refine ⟨?_, cell411⟩
  refine ⟨?_, cell410⟩
  refine ⟨?_, cell409⟩
  refine ⟨?_, cell408⟩
  trivial
private theorem cellPart432 : PacketProofs (fun k => tangentCellPacketOK row low high bound 128 (128*(432+k)) = true) 24 := by
  refine ⟨?_, cell455⟩
  refine ⟨?_, cell454⟩
  refine ⟨?_, cell453⟩
  refine ⟨?_, cell452⟩
  refine ⟨?_, cell451⟩
  refine ⟨?_, cell450⟩
  refine ⟨?_, cell449⟩
  refine ⟨?_, cell448⟩
  refine ⟨?_, cell447⟩
  refine ⟨?_, cell446⟩
  refine ⟨?_, cell445⟩
  refine ⟨?_, cell444⟩
  refine ⟨?_, cell443⟩
  refine ⟨?_, cell442⟩
  refine ⟨?_, cell441⟩
  refine ⟨?_, cell440⟩
  refine ⟨?_, cell439⟩
  refine ⟨?_, cell438⟩
  refine ⟨?_, cell437⟩
  refine ⟨?_, cell436⟩
  refine ⟨?_, cell435⟩
  refine ⟨?_, cell434⟩
  refine ⟨?_, cell433⟩
  refine ⟨?_, cell432⟩
  trivial
private theorem cellPart456 : PacketProofs (fun k => tangentCellPacketOK row low high bound 128 (128*(456+k)) = true) 24 := by
  refine ⟨?_, cell479⟩
  refine ⟨?_, cell478⟩
  refine ⟨?_, cell477⟩
  refine ⟨?_, cell476⟩
  refine ⟨?_, cell475⟩
  refine ⟨?_, cell474⟩
  refine ⟨?_, cell473⟩
  refine ⟨?_, cell472⟩
  refine ⟨?_, cell471⟩
  refine ⟨?_, cell470⟩
  refine ⟨?_, cell469⟩
  refine ⟨?_, cell468⟩
  refine ⟨?_, cell467⟩
  refine ⟨?_, cell466⟩
  refine ⟨?_, cell465⟩
  refine ⟨?_, cell464⟩
  refine ⟨?_, cell463⟩
  refine ⟨?_, cell462⟩
  refine ⟨?_, cell461⟩
  refine ⟨?_, cell460⟩
  refine ⟨?_, cell459⟩
  refine ⟨?_, cell458⟩
  refine ⟨?_, cell457⟩
  refine ⟨?_, cell456⟩
  trivial
private theorem cellPart480 : PacketProofs (fun k => tangentCellPacketOK row low high bound 128 (128*(480+k)) = true) 24 := by
  refine ⟨?_, cell503⟩
  refine ⟨?_, cell502⟩
  refine ⟨?_, cell501⟩
  refine ⟨?_, cell500⟩
  refine ⟨?_, cell499⟩
  refine ⟨?_, cell498⟩
  refine ⟨?_, cell497⟩
  refine ⟨?_, cell496⟩
  refine ⟨?_, cell495⟩
  refine ⟨?_, cell494⟩
  refine ⟨?_, cell493⟩
  refine ⟨?_, cell492⟩
  refine ⟨?_, cell491⟩
  refine ⟨?_, cell490⟩
  refine ⟨?_, cell489⟩
  refine ⟨?_, cell488⟩
  refine ⟨?_, cell487⟩
  refine ⟨?_, cell486⟩
  refine ⟨?_, cell485⟩
  refine ⟨?_, cell484⟩
  refine ⟨?_, cell483⟩
  refine ⟨?_, cell482⟩
  refine ⟨?_, cell481⟩
  refine ⟨?_, cell480⟩
  trivial
private theorem cellPart504 : PacketProofs (fun k => tangentCellPacketOK row low high bound 128 (128*(504+k)) = true) 24 := by
  refine ⟨?_, cell527⟩
  refine ⟨?_, cell526⟩
  refine ⟨?_, cell525⟩
  refine ⟨?_, cell524⟩
  refine ⟨?_, cell523⟩
  refine ⟨?_, cell522⟩
  refine ⟨?_, cell521⟩
  refine ⟨?_, cell520⟩
  refine ⟨?_, cell519⟩
  refine ⟨?_, cell518⟩
  refine ⟨?_, cell517⟩
  refine ⟨?_, cell516⟩
  refine ⟨?_, cell515⟩
  refine ⟨?_, cell514⟩
  refine ⟨?_, cell513⟩
  refine ⟨?_, cell512⟩
  refine ⟨?_, cell511⟩
  refine ⟨?_, cell510⟩
  refine ⟨?_, cell509⟩
  refine ⟨?_, cell508⟩
  refine ⟨?_, cell507⟩
  refine ⟨?_, cell506⟩
  refine ⟨?_, cell505⟩
  refine ⟨?_, cell504⟩
  trivial
private theorem cellPart528 : PacketProofs (fun k => tangentCellPacketOK row low high bound 128 (128*(528+k)) = true) 24 := by
  refine ⟨?_, cell551⟩
  refine ⟨?_, cell550⟩
  refine ⟨?_, cell549⟩
  refine ⟨?_, cell548⟩
  refine ⟨?_, cell547⟩
  refine ⟨?_, cell546⟩
  refine ⟨?_, cell545⟩
  refine ⟨?_, cell544⟩
  refine ⟨?_, cell543⟩
  refine ⟨?_, cell542⟩
  refine ⟨?_, cell541⟩
  refine ⟨?_, cell540⟩
  refine ⟨?_, cell539⟩
  refine ⟨?_, cell538⟩
  refine ⟨?_, cell537⟩
  refine ⟨?_, cell536⟩
  refine ⟨?_, cell535⟩
  refine ⟨?_, cell534⟩
  refine ⟨?_, cell533⟩
  refine ⟨?_, cell532⟩
  refine ⟨?_, cell531⟩
  refine ⟨?_, cell530⟩
  refine ⟨?_, cell529⟩
  refine ⟨?_, cell528⟩
  trivial
private theorem cellPart552 : PacketProofs (fun k => tangentCellPacketOK row low high bound 128 (128*(552+k)) = true) 24 := by
  refine ⟨?_, cell575⟩
  refine ⟨?_, cell574⟩
  refine ⟨?_, cell573⟩
  refine ⟨?_, cell572⟩
  refine ⟨?_, cell571⟩
  refine ⟨?_, cell570⟩
  refine ⟨?_, cell569⟩
  refine ⟨?_, cell568⟩
  refine ⟨?_, cell567⟩
  refine ⟨?_, cell566⟩
  refine ⟨?_, cell565⟩
  refine ⟨?_, cell564⟩
  refine ⟨?_, cell563⟩
  refine ⟨?_, cell562⟩
  refine ⟨?_, cell561⟩
  refine ⟨?_, cell560⟩
  refine ⟨?_, cell559⟩
  refine ⟨?_, cell558⟩
  refine ⟨?_, cell557⟩
  refine ⟨?_, cell556⟩
  refine ⟨?_, cell555⟩
  refine ⟨?_, cell554⟩
  refine ⟨?_, cell553⟩
  refine ⟨?_, cell552⟩
  trivial
private theorem cellPart576 : PacketProofs (fun k => tangentCellPacketOK row low high bound 128 (128*(576+k)) = true) 24 := by
  refine ⟨?_, cell599⟩
  refine ⟨?_, cell598⟩
  refine ⟨?_, cell597⟩
  refine ⟨?_, cell596⟩
  refine ⟨?_, cell595⟩
  refine ⟨?_, cell594⟩
  refine ⟨?_, cell593⟩
  refine ⟨?_, cell592⟩
  refine ⟨?_, cell591⟩
  refine ⟨?_, cell590⟩
  refine ⟨?_, cell589⟩
  refine ⟨?_, cell588⟩
  refine ⟨?_, cell587⟩
  refine ⟨?_, cell586⟩
  refine ⟨?_, cell585⟩
  refine ⟨?_, cell584⟩
  refine ⟨?_, cell583⟩
  refine ⟨?_, cell582⟩
  refine ⟨?_, cell581⟩
  refine ⟨?_, cell580⟩
  refine ⟨?_, cell579⟩
  refine ⟨?_, cell578⟩
  refine ⟨?_, cell577⟩
  refine ⟨?_, cell576⟩
  trivial
private theorem cellPart600 : PacketProofs (fun k => tangentCellPacketOK row low high bound 128 (128*(600+k)) = true) 24 := by
  refine ⟨?_, cell623⟩
  refine ⟨?_, cell622⟩
  refine ⟨?_, cell621⟩
  refine ⟨?_, cell620⟩
  refine ⟨?_, cell619⟩
  refine ⟨?_, cell618⟩
  refine ⟨?_, cell617⟩
  refine ⟨?_, cell616⟩
  refine ⟨?_, cell615⟩
  refine ⟨?_, cell614⟩
  refine ⟨?_, cell613⟩
  refine ⟨?_, cell612⟩
  refine ⟨?_, cell611⟩
  refine ⟨?_, cell610⟩
  refine ⟨?_, cell609⟩
  refine ⟨?_, cell608⟩
  refine ⟨?_, cell607⟩
  refine ⟨?_, cell606⟩
  refine ⟨?_, cell605⟩
  refine ⟨?_, cell604⟩
  refine ⟨?_, cell603⟩
  refine ⟨?_, cell602⟩
  refine ⟨?_, cell601⟩
  refine ⟨?_, cell600⟩
  trivial
private theorem cellPart624 : PacketProofs (fun k => tangentCellPacketOK row low high bound 128 (128*(624+k)) = true) 24 := by
  refine ⟨?_, cell647⟩
  refine ⟨?_, cell646⟩
  refine ⟨?_, cell645⟩
  refine ⟨?_, cell644⟩
  refine ⟨?_, cell643⟩
  refine ⟨?_, cell642⟩
  refine ⟨?_, cell641⟩
  refine ⟨?_, cell640⟩
  refine ⟨?_, cell639⟩
  refine ⟨?_, cell638⟩
  refine ⟨?_, cell637⟩
  refine ⟨?_, cell636⟩
  refine ⟨?_, cell635⟩
  refine ⟨?_, cell634⟩
  refine ⟨?_, cell633⟩
  refine ⟨?_, cell632⟩
  refine ⟨?_, cell631⟩
  refine ⟨?_, cell630⟩
  refine ⟨?_, cell629⟩
  refine ⟨?_, cell628⟩
  refine ⟨?_, cell627⟩
  refine ⟨?_, cell626⟩
  refine ⟨?_, cell625⟩
  refine ⟨?_, cell624⟩
  trivial
private theorem cellPart648 : PacketProofs (fun k => tangentCellPacketOK row low high bound 128 (128*(648+k)) = true) 24 := by
  refine ⟨?_, cell671⟩
  refine ⟨?_, cell670⟩
  refine ⟨?_, cell669⟩
  refine ⟨?_, cell668⟩
  refine ⟨?_, cell667⟩
  refine ⟨?_, cell666⟩
  refine ⟨?_, cell665⟩
  refine ⟨?_, cell664⟩
  refine ⟨?_, cell663⟩
  refine ⟨?_, cell662⟩
  refine ⟨?_, cell661⟩
  refine ⟨?_, cell660⟩
  refine ⟨?_, cell659⟩
  refine ⟨?_, cell658⟩
  refine ⟨?_, cell657⟩
  refine ⟨?_, cell656⟩
  refine ⟨?_, cell655⟩
  refine ⟨?_, cell654⟩
  refine ⟨?_, cell653⟩
  refine ⟨?_, cell652⟩
  refine ⟨?_, cell651⟩
  refine ⟨?_, cell650⟩
  refine ⟨?_, cell649⟩
  refine ⟨?_, cell648⟩
  trivial
private theorem cellPart672 : PacketProofs (fun k => tangentCellPacketOK row low high bound 128 (128*(672+k)) = true) 24 := by
  refine ⟨?_, cell695⟩
  refine ⟨?_, cell694⟩
  refine ⟨?_, cell693⟩
  refine ⟨?_, cell692⟩
  refine ⟨?_, cell691⟩
  refine ⟨?_, cell690⟩
  refine ⟨?_, cell689⟩
  refine ⟨?_, cell688⟩
  refine ⟨?_, cell687⟩
  refine ⟨?_, cell686⟩
  refine ⟨?_, cell685⟩
  refine ⟨?_, cell684⟩
  refine ⟨?_, cell683⟩
  refine ⟨?_, cell682⟩
  refine ⟨?_, cell681⟩
  refine ⟨?_, cell680⟩
  refine ⟨?_, cell679⟩
  refine ⟨?_, cell678⟩
  refine ⟨?_, cell677⟩
  refine ⟨?_, cell676⟩
  refine ⟨?_, cell675⟩
  refine ⟨?_, cell674⟩
  refine ⟨?_, cell673⟩
  refine ⟨?_, cell672⟩
  trivial
private theorem cellPart696 : PacketProofs (fun k => tangentCellPacketOK row low high bound 128 (128*(696+k)) = true) 24 := by
  refine ⟨?_, cell719⟩
  refine ⟨?_, cell718⟩
  refine ⟨?_, cell717⟩
  refine ⟨?_, cell716⟩
  refine ⟨?_, cell715⟩
  refine ⟨?_, cell714⟩
  refine ⟨?_, cell713⟩
  refine ⟨?_, cell712⟩
  refine ⟨?_, cell711⟩
  refine ⟨?_, cell710⟩
  refine ⟨?_, cell709⟩
  refine ⟨?_, cell708⟩
  refine ⟨?_, cell707⟩
  refine ⟨?_, cell706⟩
  refine ⟨?_, cell705⟩
  refine ⟨?_, cell704⟩
  refine ⟨?_, cell703⟩
  refine ⟨?_, cell702⟩
  refine ⟨?_, cell701⟩
  refine ⟨?_, cell700⟩
  refine ⟨?_, cell699⟩
  refine ⟨?_, cell698⟩
  refine ⟨?_, cell697⟩
  refine ⟨?_, cell696⟩
  trivial
private theorem cellPart720 : PacketProofs (fun k => tangentCellPacketOK row low high bound 128 (128*(720+k)) = true) 24 := by
  refine ⟨?_, cell743⟩
  refine ⟨?_, cell742⟩
  refine ⟨?_, cell741⟩
  refine ⟨?_, cell740⟩
  refine ⟨?_, cell739⟩
  refine ⟨?_, cell738⟩
  refine ⟨?_, cell737⟩
  refine ⟨?_, cell736⟩
  refine ⟨?_, cell735⟩
  refine ⟨?_, cell734⟩
  refine ⟨?_, cell733⟩
  refine ⟨?_, cell732⟩
  refine ⟨?_, cell731⟩
  refine ⟨?_, cell730⟩
  refine ⟨?_, cell729⟩
  refine ⟨?_, cell728⟩
  refine ⟨?_, cell727⟩
  refine ⟨?_, cell726⟩
  refine ⟨?_, cell725⟩
  refine ⟨?_, cell724⟩
  refine ⟨?_, cell723⟩
  refine ⟨?_, cell722⟩
  refine ⟨?_, cell721⟩
  refine ⟨?_, cell720⟩
  trivial
private theorem cellPart744 : PacketProofs (fun k => tangentCellPacketOK row low high bound 128 (128*(744+k)) = true) 24 := by
  refine ⟨?_, cell767⟩
  refine ⟨?_, cell766⟩
  refine ⟨?_, cell765⟩
  refine ⟨?_, cell764⟩
  refine ⟨?_, cell763⟩
  refine ⟨?_, cell762⟩
  refine ⟨?_, cell761⟩
  refine ⟨?_, cell760⟩
  refine ⟨?_, cell759⟩
  refine ⟨?_, cell758⟩
  refine ⟨?_, cell757⟩
  refine ⟨?_, cell756⟩
  refine ⟨?_, cell755⟩
  refine ⟨?_, cell754⟩
  refine ⟨?_, cell753⟩
  refine ⟨?_, cell752⟩
  refine ⟨?_, cell751⟩
  refine ⟨?_, cell750⟩
  refine ⟨?_, cell749⟩
  refine ⟨?_, cell748⟩
  refine ⟨?_, cell747⟩
  refine ⟨?_, cell746⟩
  refine ⟨?_, cell745⟩
  refine ⟨?_, cell744⟩
  trivial
private theorem cellPart768 : PacketProofs (fun k => tangentCellPacketOK row low high bound 128 (128*(768+k)) = true) 24 := by
  refine ⟨?_, cell791⟩
  refine ⟨?_, cell790⟩
  refine ⟨?_, cell789⟩
  refine ⟨?_, cell788⟩
  refine ⟨?_, cell787⟩
  refine ⟨?_, cell786⟩
  refine ⟨?_, cell785⟩
  refine ⟨?_, cell784⟩
  refine ⟨?_, cell783⟩
  refine ⟨?_, cell782⟩
  refine ⟨?_, cell781⟩
  refine ⟨?_, cell780⟩
  refine ⟨?_, cell779⟩
  refine ⟨?_, cell778⟩
  refine ⟨?_, cell777⟩
  refine ⟨?_, cell776⟩
  refine ⟨?_, cell775⟩
  refine ⟨?_, cell774⟩
  refine ⟨?_, cell773⟩
  refine ⟨?_, cell772⟩
  refine ⟨?_, cell771⟩
  refine ⟨?_, cell770⟩
  refine ⟨?_, cell769⟩
  refine ⟨?_, cell768⟩
  trivial
private theorem cellPart792 : PacketProofs (fun k => tangentCellPacketOK row low high bound 128 (128*(792+k)) = true) 24 := by
  refine ⟨?_, cell815⟩
  refine ⟨?_, cell814⟩
  refine ⟨?_, cell813⟩
  refine ⟨?_, cell812⟩
  refine ⟨?_, cell811⟩
  refine ⟨?_, cell810⟩
  refine ⟨?_, cell809⟩
  refine ⟨?_, cell808⟩
  refine ⟨?_, cell807⟩
  refine ⟨?_, cell806⟩
  refine ⟨?_, cell805⟩
  refine ⟨?_, cell804⟩
  refine ⟨?_, cell803⟩
  refine ⟨?_, cell802⟩
  refine ⟨?_, cell801⟩
  refine ⟨?_, cell800⟩
  refine ⟨?_, cell799⟩
  refine ⟨?_, cell798⟩
  refine ⟨?_, cell797⟩
  refine ⟨?_, cell796⟩
  refine ⟨?_, cell795⟩
  refine ⟨?_, cell794⟩
  refine ⟨?_, cell793⟩
  refine ⟨?_, cell792⟩
  trivial
private theorem cellPart816 : PacketProofs (fun k => tangentCellPacketOK row low high bound 128 (128*(816+k)) = true) 24 := by
  refine ⟨?_, cell839⟩
  refine ⟨?_, cell838⟩
  refine ⟨?_, cell837⟩
  refine ⟨?_, cell836⟩
  refine ⟨?_, cell835⟩
  refine ⟨?_, cell834⟩
  refine ⟨?_, cell833⟩
  refine ⟨?_, cell832⟩
  refine ⟨?_, cell831⟩
  refine ⟨?_, cell830⟩
  refine ⟨?_, cell829⟩
  refine ⟨?_, cell828⟩
  refine ⟨?_, cell827⟩
  refine ⟨?_, cell826⟩
  refine ⟨?_, cell825⟩
  refine ⟨?_, cell824⟩
  refine ⟨?_, cell823⟩
  refine ⟨?_, cell822⟩
  refine ⟨?_, cell821⟩
  refine ⟨?_, cell820⟩
  refine ⟨?_, cell819⟩
  refine ⟨?_, cell818⟩
  refine ⟨?_, cell817⟩
  refine ⟨?_, cell816⟩
  trivial
private theorem cellPart840 : PacketProofs (fun k => tangentCellPacketOK row low high bound 128 (128*(840+k)) = true) 24 := by
  refine ⟨?_, cell863⟩
  refine ⟨?_, cell862⟩
  refine ⟨?_, cell861⟩
  refine ⟨?_, cell860⟩
  refine ⟨?_, cell859⟩
  refine ⟨?_, cell858⟩
  refine ⟨?_, cell857⟩
  refine ⟨?_, cell856⟩
  refine ⟨?_, cell855⟩
  refine ⟨?_, cell854⟩
  refine ⟨?_, cell853⟩
  refine ⟨?_, cell852⟩
  refine ⟨?_, cell851⟩
  refine ⟨?_, cell850⟩
  refine ⟨?_, cell849⟩
  refine ⟨?_, cell848⟩
  refine ⟨?_, cell847⟩
  refine ⟨?_, cell846⟩
  refine ⟨?_, cell845⟩
  refine ⟨?_, cell844⟩
  refine ⟨?_, cell843⟩
  refine ⟨?_, cell842⟩
  refine ⟨?_, cell841⟩
  refine ⟨?_, cell840⟩
  trivial
private theorem cellPart864 : PacketProofs (fun k => tangentCellPacketOK row low high bound 128 (128*(864+k)) = true) 24 := by
  refine ⟨?_, cell887⟩
  refine ⟨?_, cell886⟩
  refine ⟨?_, cell885⟩
  refine ⟨?_, cell884⟩
  refine ⟨?_, cell883⟩
  refine ⟨?_, cell882⟩
  refine ⟨?_, cell881⟩
  refine ⟨?_, cell880⟩
  refine ⟨?_, cell879⟩
  refine ⟨?_, cell878⟩
  refine ⟨?_, cell877⟩
  refine ⟨?_, cell876⟩
  refine ⟨?_, cell875⟩
  refine ⟨?_, cell874⟩
  refine ⟨?_, cell873⟩
  refine ⟨?_, cell872⟩
  refine ⟨?_, cell871⟩
  refine ⟨?_, cell870⟩
  refine ⟨?_, cell869⟩
  refine ⟨?_, cell868⟩
  refine ⟨?_, cell867⟩
  refine ⟨?_, cell866⟩
  refine ⟨?_, cell865⟩
  refine ⟨?_, cell864⟩
  trivial
private theorem cellPart888 : PacketProofs (fun k => tangentCellPacketOK row low high bound 128 (128*(888+k)) = true) 24 := by
  refine ⟨?_, cell911⟩
  refine ⟨?_, cell910⟩
  refine ⟨?_, cell909⟩
  refine ⟨?_, cell908⟩
  refine ⟨?_, cell907⟩
  refine ⟨?_, cell906⟩
  refine ⟨?_, cell905⟩
  refine ⟨?_, cell904⟩
  refine ⟨?_, cell903⟩
  refine ⟨?_, cell902⟩
  refine ⟨?_, cell901⟩
  refine ⟨?_, cell900⟩
  refine ⟨?_, cell899⟩
  refine ⟨?_, cell898⟩
  refine ⟨?_, cell897⟩
  refine ⟨?_, cell896⟩
  refine ⟨?_, cell895⟩
  refine ⟨?_, cell894⟩
  refine ⟨?_, cell893⟩
  refine ⟨?_, cell892⟩
  refine ⟨?_, cell891⟩
  refine ⟨?_, cell890⟩
  refine ⟨?_, cell889⟩
  refine ⟨?_, cell888⟩
  trivial
private theorem cellPart912 : PacketProofs (fun k => tangentCellPacketOK row low high bound 128 (128*(912+k)) = true) 24 := by
  refine ⟨?_, cell935⟩
  refine ⟨?_, cell934⟩
  refine ⟨?_, cell933⟩
  refine ⟨?_, cell932⟩
  refine ⟨?_, cell931⟩
  refine ⟨?_, cell930⟩
  refine ⟨?_, cell929⟩
  refine ⟨?_, cell928⟩
  refine ⟨?_, cell927⟩
  refine ⟨?_, cell926⟩
  refine ⟨?_, cell925⟩
  refine ⟨?_, cell924⟩
  refine ⟨?_, cell923⟩
  refine ⟨?_, cell922⟩
  refine ⟨?_, cell921⟩
  refine ⟨?_, cell920⟩
  refine ⟨?_, cell919⟩
  refine ⟨?_, cell918⟩
  refine ⟨?_, cell917⟩
  refine ⟨?_, cell916⟩
  refine ⟨?_, cell915⟩
  refine ⟨?_, cell914⟩
  refine ⟨?_, cell913⟩
  refine ⟨?_, cell912⟩
  trivial
private theorem cellPart936 : PacketProofs (fun k => tangentCellPacketOK row low high bound 128 (128*(936+k)) = true) 24 := by
  refine ⟨?_, cell959⟩
  refine ⟨?_, cell958⟩
  refine ⟨?_, cell957⟩
  refine ⟨?_, cell956⟩
  refine ⟨?_, cell955⟩
  refine ⟨?_, cell954⟩
  refine ⟨?_, cell953⟩
  refine ⟨?_, cell952⟩
  refine ⟨?_, cell951⟩
  refine ⟨?_, cell950⟩
  refine ⟨?_, cell949⟩
  refine ⟨?_, cell948⟩
  refine ⟨?_, cell947⟩
  refine ⟨?_, cell946⟩
  refine ⟨?_, cell945⟩
  refine ⟨?_, cell944⟩
  refine ⟨?_, cell943⟩
  refine ⟨?_, cell942⟩
  refine ⟨?_, cell941⟩
  refine ⟨?_, cell940⟩
  refine ⟨?_, cell939⟩
  refine ⟨?_, cell938⟩
  refine ⟨?_, cell937⟩
  refine ⟨?_, cell936⟩
  trivial
private theorem cellPart960 : PacketProofs (fun k => tangentCellPacketOK row low high bound 128 (128*(960+k)) = true) 24 := by
  refine ⟨?_, cell983⟩
  refine ⟨?_, cell982⟩
  refine ⟨?_, cell981⟩
  refine ⟨?_, cell980⟩
  refine ⟨?_, cell979⟩
  refine ⟨?_, cell978⟩
  refine ⟨?_, cell977⟩
  refine ⟨?_, cell976⟩
  refine ⟨?_, cell975⟩
  refine ⟨?_, cell974⟩
  refine ⟨?_, cell973⟩
  refine ⟨?_, cell972⟩
  refine ⟨?_, cell971⟩
  refine ⟨?_, cell970⟩
  refine ⟨?_, cell969⟩
  refine ⟨?_, cell968⟩
  refine ⟨?_, cell967⟩
  refine ⟨?_, cell966⟩
  refine ⟨?_, cell965⟩
  refine ⟨?_, cell964⟩
  refine ⟨?_, cell963⟩
  refine ⟨?_, cell962⟩
  refine ⟨?_, cell961⟩
  refine ⟨?_, cell960⟩
  trivial
private theorem cellPart984 : PacketProofs (fun k => tangentCellPacketOK row low high bound 128 (128*(984+k)) = true) 24 := by
  refine ⟨?_, cell1007⟩
  refine ⟨?_, cell1006⟩
  refine ⟨?_, cell1005⟩
  refine ⟨?_, cell1004⟩
  refine ⟨?_, cell1003⟩
  refine ⟨?_, cell1002⟩
  refine ⟨?_, cell1001⟩
  refine ⟨?_, cell1000⟩
  refine ⟨?_, cell999⟩
  refine ⟨?_, cell998⟩
  refine ⟨?_, cell997⟩
  refine ⟨?_, cell996⟩
  refine ⟨?_, cell995⟩
  refine ⟨?_, cell994⟩
  refine ⟨?_, cell993⟩
  refine ⟨?_, cell992⟩
  refine ⟨?_, cell991⟩
  refine ⟨?_, cell990⟩
  refine ⟨?_, cell989⟩
  refine ⟨?_, cell988⟩
  refine ⟨?_, cell987⟩
  refine ⟨?_, cell986⟩
  refine ⟨?_, cell985⟩
  refine ⟨?_, cell984⟩
  trivial
private theorem cellPart1008 : PacketProofs (fun k => tangentCellPacketOK row low high bound 128 (128*(1008+k)) = true) 24 := by
  refine ⟨?_, cell1031⟩
  refine ⟨?_, cell1030⟩
  refine ⟨?_, cell1029⟩
  refine ⟨?_, cell1028⟩
  refine ⟨?_, cell1027⟩
  refine ⟨?_, cell1026⟩
  refine ⟨?_, cell1025⟩
  refine ⟨?_, cell1024⟩
  refine ⟨?_, cell1023⟩
  refine ⟨?_, cell1022⟩
  refine ⟨?_, cell1021⟩
  refine ⟨?_, cell1020⟩
  refine ⟨?_, cell1019⟩
  refine ⟨?_, cell1018⟩
  refine ⟨?_, cell1017⟩
  refine ⟨?_, cell1016⟩
  refine ⟨?_, cell1015⟩
  refine ⟨?_, cell1014⟩
  refine ⟨?_, cell1013⟩
  refine ⟨?_, cell1012⟩
  refine ⟨?_, cell1011⟩
  refine ⟨?_, cell1010⟩
  refine ⟨?_, cell1009⟩
  refine ⟨?_, cell1008⟩
  trivial
private theorem cellPart1032 : PacketProofs (fun k => tangentCellPacketOK row low high bound 128 (128*(1032+k)) = true) 24 := by
  refine ⟨?_, cell1055⟩
  refine ⟨?_, cell1054⟩
  refine ⟨?_, cell1053⟩
  refine ⟨?_, cell1052⟩
  refine ⟨?_, cell1051⟩
  refine ⟨?_, cell1050⟩
  refine ⟨?_, cell1049⟩
  refine ⟨?_, cell1048⟩
  refine ⟨?_, cell1047⟩
  refine ⟨?_, cell1046⟩
  refine ⟨?_, cell1045⟩
  refine ⟨?_, cell1044⟩
  refine ⟨?_, cell1043⟩
  refine ⟨?_, cell1042⟩
  refine ⟨?_, cell1041⟩
  refine ⟨?_, cell1040⟩
  refine ⟨?_, cell1039⟩
  refine ⟨?_, cell1038⟩
  refine ⟨?_, cell1037⟩
  refine ⟨?_, cell1036⟩
  refine ⟨?_, cell1035⟩
  refine ⟨?_, cell1034⟩
  refine ⟨?_, cell1033⟩
  refine ⟨?_, cell1032⟩
  trivial
private theorem cellPart1056 : PacketProofs (fun k => tangentCellPacketOK row low high bound 128 (128*(1056+k)) = true) 24 := by
  refine ⟨?_, cell1079⟩
  refine ⟨?_, cell1078⟩
  refine ⟨?_, cell1077⟩
  refine ⟨?_, cell1076⟩
  refine ⟨?_, cell1075⟩
  refine ⟨?_, cell1074⟩
  refine ⟨?_, cell1073⟩
  refine ⟨?_, cell1072⟩
  refine ⟨?_, cell1071⟩
  refine ⟨?_, cell1070⟩
  refine ⟨?_, cell1069⟩
  refine ⟨?_, cell1068⟩
  refine ⟨?_, cell1067⟩
  refine ⟨?_, cell1066⟩
  refine ⟨?_, cell1065⟩
  refine ⟨?_, cell1064⟩
  refine ⟨?_, cell1063⟩
  refine ⟨?_, cell1062⟩
  refine ⟨?_, cell1061⟩
  refine ⟨?_, cell1060⟩
  refine ⟨?_, cell1059⟩
  refine ⟨?_, cell1058⟩
  refine ⟨?_, cell1057⟩
  refine ⟨?_, cell1056⟩
  trivial
private theorem cellPart1080 : PacketProofs (fun k => tangentCellPacketOK row low high bound 128 (128*(1080+k)) = true) 24 := by
  refine ⟨?_, cell1103⟩
  refine ⟨?_, cell1102⟩
  refine ⟨?_, cell1101⟩
  refine ⟨?_, cell1100⟩
  refine ⟨?_, cell1099⟩
  refine ⟨?_, cell1098⟩
  refine ⟨?_, cell1097⟩
  refine ⟨?_, cell1096⟩
  refine ⟨?_, cell1095⟩
  refine ⟨?_, cell1094⟩
  refine ⟨?_, cell1093⟩
  refine ⟨?_, cell1092⟩
  refine ⟨?_, cell1091⟩
  refine ⟨?_, cell1090⟩
  refine ⟨?_, cell1089⟩
  refine ⟨?_, cell1088⟩
  refine ⟨?_, cell1087⟩
  refine ⟨?_, cell1086⟩
  refine ⟨?_, cell1085⟩
  refine ⟨?_, cell1084⟩
  refine ⟨?_, cell1083⟩
  refine ⟨?_, cell1082⟩
  refine ⟨?_, cell1081⟩
  refine ⟨?_, cell1080⟩
  trivial
private theorem cellPart1104 : PacketProofs (fun k => tangentCellPacketOK row low high bound 128 (128*(1104+k)) = true) 24 := by
  refine ⟨?_, cell1127⟩
  refine ⟨?_, cell1126⟩
  refine ⟨?_, cell1125⟩
  refine ⟨?_, cell1124⟩
  refine ⟨?_, cell1123⟩
  refine ⟨?_, cell1122⟩
  refine ⟨?_, cell1121⟩
  refine ⟨?_, cell1120⟩
  refine ⟨?_, cell1119⟩
  refine ⟨?_, cell1118⟩
  refine ⟨?_, cell1117⟩
  refine ⟨?_, cell1116⟩
  refine ⟨?_, cell1115⟩
  refine ⟨?_, cell1114⟩
  refine ⟨?_, cell1113⟩
  refine ⟨?_, cell1112⟩
  refine ⟨?_, cell1111⟩
  refine ⟨?_, cell1110⟩
  refine ⟨?_, cell1109⟩
  refine ⟨?_, cell1108⟩
  refine ⟨?_, cell1107⟩
  refine ⟨?_, cell1106⟩
  refine ⟨?_, cell1105⟩
  refine ⟨?_, cell1104⟩
  trivial
private theorem cellPart1128 : PacketProofs (fun k => tangentCellPacketOK row low high bound 128 (128*(1128+k)) = true) 24 := by
  refine ⟨?_, cell1151⟩
  refine ⟨?_, cell1150⟩
  refine ⟨?_, cell1149⟩
  refine ⟨?_, cell1148⟩
  refine ⟨?_, cell1147⟩
  refine ⟨?_, cell1146⟩
  refine ⟨?_, cell1145⟩
  refine ⟨?_, cell1144⟩
  refine ⟨?_, cell1143⟩
  refine ⟨?_, cell1142⟩
  refine ⟨?_, cell1141⟩
  refine ⟨?_, cell1140⟩
  refine ⟨?_, cell1139⟩
  refine ⟨?_, cell1138⟩
  refine ⟨?_, cell1137⟩
  refine ⟨?_, cell1136⟩
  refine ⟨?_, cell1135⟩
  refine ⟨?_, cell1134⟩
  refine ⟨?_, cell1133⟩
  refine ⟨?_, cell1132⟩
  refine ⟨?_, cell1131⟩
  refine ⟨?_, cell1130⟩
  refine ⟨?_, cell1129⟩
  refine ⟨?_, cell1128⟩
  trivial
private theorem cellPart1152 : PacketProofs (fun k => tangentCellPacketOK row low high bound 128 (128*(1152+k)) = true) 24 := by
  refine ⟨?_, cell1175⟩
  refine ⟨?_, cell1174⟩
  refine ⟨?_, cell1173⟩
  refine ⟨?_, cell1172⟩
  refine ⟨?_, cell1171⟩
  refine ⟨?_, cell1170⟩
  refine ⟨?_, cell1169⟩
  refine ⟨?_, cell1168⟩
  refine ⟨?_, cell1167⟩
  refine ⟨?_, cell1166⟩
  refine ⟨?_, cell1165⟩
  refine ⟨?_, cell1164⟩
  refine ⟨?_, cell1163⟩
  refine ⟨?_, cell1162⟩
  refine ⟨?_, cell1161⟩
  refine ⟨?_, cell1160⟩
  refine ⟨?_, cell1159⟩
  refine ⟨?_, cell1158⟩
  refine ⟨?_, cell1157⟩
  refine ⟨?_, cell1156⟩
  refine ⟨?_, cell1155⟩
  refine ⟨?_, cell1154⟩
  refine ⟨?_, cell1153⟩
  refine ⟨?_, cell1152⟩
  trivial
private theorem cellPart1176 : PacketProofs (fun k => tangentCellPacketOK row low high bound 128 (128*(1176+k)) = true) 24 := by
  refine ⟨?_, cell1199⟩
  refine ⟨?_, cell1198⟩
  refine ⟨?_, cell1197⟩
  refine ⟨?_, cell1196⟩
  refine ⟨?_, cell1195⟩
  refine ⟨?_, cell1194⟩
  refine ⟨?_, cell1193⟩
  refine ⟨?_, cell1192⟩
  refine ⟨?_, cell1191⟩
  refine ⟨?_, cell1190⟩
  refine ⟨?_, cell1189⟩
  refine ⟨?_, cell1188⟩
  refine ⟨?_, cell1187⟩
  refine ⟨?_, cell1186⟩
  refine ⟨?_, cell1185⟩
  refine ⟨?_, cell1184⟩
  refine ⟨?_, cell1183⟩
  refine ⟨?_, cell1182⟩
  refine ⟨?_, cell1181⟩
  refine ⟨?_, cell1180⟩
  refine ⟨?_, cell1179⟩
  refine ⟨?_, cell1178⟩
  refine ⟨?_, cell1177⟩
  refine ⟨?_, cell1176⟩
  trivial
private theorem cellPart1200 : PacketProofs (fun k => tangentCellPacketOK row low high bound 128 (128*(1200+k)) = true) 24 := by
  refine ⟨?_, cell1223⟩
  refine ⟨?_, cell1222⟩
  refine ⟨?_, cell1221⟩
  refine ⟨?_, cell1220⟩
  refine ⟨?_, cell1219⟩
  refine ⟨?_, cell1218⟩
  refine ⟨?_, cell1217⟩
  refine ⟨?_, cell1216⟩
  refine ⟨?_, cell1215⟩
  refine ⟨?_, cell1214⟩
  refine ⟨?_, cell1213⟩
  refine ⟨?_, cell1212⟩
  refine ⟨?_, cell1211⟩
  refine ⟨?_, cell1210⟩
  refine ⟨?_, cell1209⟩
  refine ⟨?_, cell1208⟩
  refine ⟨?_, cell1207⟩
  refine ⟨?_, cell1206⟩
  refine ⟨?_, cell1205⟩
  refine ⟨?_, cell1204⟩
  refine ⟨?_, cell1203⟩
  refine ⟨?_, cell1202⟩
  refine ⟨?_, cell1201⟩
  refine ⟨?_, cell1200⟩
  trivial
private theorem cellPart1224 : PacketProofs (fun k => tangentCellPacketOK row low high bound 128 (128*(1224+k)) = true) 24 := by
  refine ⟨?_, cell1247⟩
  refine ⟨?_, cell1246⟩
  refine ⟨?_, cell1245⟩
  refine ⟨?_, cell1244⟩
  refine ⟨?_, cell1243⟩
  refine ⟨?_, cell1242⟩
  refine ⟨?_, cell1241⟩
  refine ⟨?_, cell1240⟩
  refine ⟨?_, cell1239⟩
  refine ⟨?_, cell1238⟩
  refine ⟨?_, cell1237⟩
  refine ⟨?_, cell1236⟩
  refine ⟨?_, cell1235⟩
  refine ⟨?_, cell1234⟩
  refine ⟨?_, cell1233⟩
  refine ⟨?_, cell1232⟩
  refine ⟨?_, cell1231⟩
  refine ⟨?_, cell1230⟩
  refine ⟨?_, cell1229⟩
  refine ⟨?_, cell1228⟩
  refine ⟨?_, cell1227⟩
  refine ⟨?_, cell1226⟩
  refine ⟨?_, cell1225⟩
  refine ⟨?_, cell1224⟩
  trivial
private theorem cellPart1248 : PacketProofs (fun k => tangentCellPacketOK row low high bound 128 (128*(1248+k)) = true) 24 := by
  refine ⟨?_, cell1271⟩
  refine ⟨?_, cell1270⟩
  refine ⟨?_, cell1269⟩
  refine ⟨?_, cell1268⟩
  refine ⟨?_, cell1267⟩
  refine ⟨?_, cell1266⟩
  refine ⟨?_, cell1265⟩
  refine ⟨?_, cell1264⟩
  refine ⟨?_, cell1263⟩
  refine ⟨?_, cell1262⟩
  refine ⟨?_, cell1261⟩
  refine ⟨?_, cell1260⟩
  refine ⟨?_, cell1259⟩
  refine ⟨?_, cell1258⟩
  refine ⟨?_, cell1257⟩
  refine ⟨?_, cell1256⟩
  refine ⟨?_, cell1255⟩
  refine ⟨?_, cell1254⟩
  refine ⟨?_, cell1253⟩
  refine ⟨?_, cell1252⟩
  refine ⟨?_, cell1251⟩
  refine ⟨?_, cell1250⟩
  refine ⟨?_, cell1249⟩
  refine ⟨?_, cell1248⟩
  trivial
private theorem cellPart1272 : PacketProofs (fun k => tangentCellPacketOK row low high bound 128 (128*(1272+k)) = true) 24 := by
  refine ⟨?_, cell1295⟩
  refine ⟨?_, cell1294⟩
  refine ⟨?_, cell1293⟩
  refine ⟨?_, cell1292⟩
  refine ⟨?_, cell1291⟩
  refine ⟨?_, cell1290⟩
  refine ⟨?_, cell1289⟩
  refine ⟨?_, cell1288⟩
  refine ⟨?_, cell1287⟩
  refine ⟨?_, cell1286⟩
  refine ⟨?_, cell1285⟩
  refine ⟨?_, cell1284⟩
  refine ⟨?_, cell1283⟩
  refine ⟨?_, cell1282⟩
  refine ⟨?_, cell1281⟩
  refine ⟨?_, cell1280⟩
  refine ⟨?_, cell1279⟩
  refine ⟨?_, cell1278⟩
  refine ⟨?_, cell1277⟩
  refine ⟨?_, cell1276⟩
  refine ⟨?_, cell1275⟩
  refine ⟨?_, cell1274⟩
  refine ⟨?_, cell1273⟩
  refine ⟨?_, cell1272⟩
  trivial
private theorem cellPart1296 : PacketProofs (fun k => tangentCellPacketOK row low high bound 128 (128*(1296+k)) = true) 24 := by
  refine ⟨?_, cell1319⟩
  refine ⟨?_, cell1318⟩
  refine ⟨?_, cell1317⟩
  refine ⟨?_, cell1316⟩
  refine ⟨?_, cell1315⟩
  refine ⟨?_, cell1314⟩
  refine ⟨?_, cell1313⟩
  refine ⟨?_, cell1312⟩
  refine ⟨?_, cell1311⟩
  refine ⟨?_, cell1310⟩
  refine ⟨?_, cell1309⟩
  refine ⟨?_, cell1308⟩
  refine ⟨?_, cell1307⟩
  refine ⟨?_, cell1306⟩
  refine ⟨?_, cell1305⟩
  refine ⟨?_, cell1304⟩
  refine ⟨?_, cell1303⟩
  refine ⟨?_, cell1302⟩
  refine ⟨?_, cell1301⟩
  refine ⟨?_, cell1300⟩
  refine ⟨?_, cell1299⟩
  refine ⟨?_, cell1298⟩
  refine ⟨?_, cell1297⟩
  refine ⟨?_, cell1296⟩
  trivial
private theorem cellPart1320 : PacketProofs (fun k => tangentCellPacketOK row low high bound 128 (128*(1320+k)) = true) 24 := by
  refine ⟨?_, cell1343⟩
  refine ⟨?_, cell1342⟩
  refine ⟨?_, cell1341⟩
  refine ⟨?_, cell1340⟩
  refine ⟨?_, cell1339⟩
  refine ⟨?_, cell1338⟩
  refine ⟨?_, cell1337⟩
  refine ⟨?_, cell1336⟩
  refine ⟨?_, cell1335⟩
  refine ⟨?_, cell1334⟩
  refine ⟨?_, cell1333⟩
  refine ⟨?_, cell1332⟩
  refine ⟨?_, cell1331⟩
  refine ⟨?_, cell1330⟩
  refine ⟨?_, cell1329⟩
  refine ⟨?_, cell1328⟩
  refine ⟨?_, cell1327⟩
  refine ⟨?_, cell1326⟩
  refine ⟨?_, cell1325⟩
  refine ⟨?_, cell1324⟩
  refine ⟨?_, cell1323⟩
  refine ⟨?_, cell1322⟩
  refine ⟨?_, cell1321⟩
  refine ⟨?_, cell1320⟩
  trivial
private theorem cellPart1344 : PacketProofs (fun k => tangentCellPacketOK row low high bound 128 (128*(1344+k)) = true) 24 := by
  refine ⟨?_, cell1367⟩
  refine ⟨?_, cell1366⟩
  refine ⟨?_, cell1365⟩
  refine ⟨?_, cell1364⟩
  refine ⟨?_, cell1363⟩
  refine ⟨?_, cell1362⟩
  refine ⟨?_, cell1361⟩
  refine ⟨?_, cell1360⟩
  refine ⟨?_, cell1359⟩
  refine ⟨?_, cell1358⟩
  refine ⟨?_, cell1357⟩
  refine ⟨?_, cell1356⟩
  refine ⟨?_, cell1355⟩
  refine ⟨?_, cell1354⟩
  refine ⟨?_, cell1353⟩
  refine ⟨?_, cell1352⟩
  refine ⟨?_, cell1351⟩
  refine ⟨?_, cell1350⟩
  refine ⟨?_, cell1349⟩
  refine ⟨?_, cell1348⟩
  refine ⟨?_, cell1347⟩
  refine ⟨?_, cell1346⟩
  refine ⟨?_, cell1345⟩
  refine ⟨?_, cell1344⟩
  trivial
private theorem cellPart1368 : PacketProofs (fun k => tangentCellPacketOK row low high bound 128 (128*(1368+k)) = true) 24 := by
  refine ⟨?_, cell1391⟩
  refine ⟨?_, cell1390⟩
  refine ⟨?_, cell1389⟩
  refine ⟨?_, cell1388⟩
  refine ⟨?_, cell1387⟩
  refine ⟨?_, cell1386⟩
  refine ⟨?_, cell1385⟩
  refine ⟨?_, cell1384⟩
  refine ⟨?_, cell1383⟩
  refine ⟨?_, cell1382⟩
  refine ⟨?_, cell1381⟩
  refine ⟨?_, cell1380⟩
  refine ⟨?_, cell1379⟩
  refine ⟨?_, cell1378⟩
  refine ⟨?_, cell1377⟩
  refine ⟨?_, cell1376⟩
  refine ⟨?_, cell1375⟩
  refine ⟨?_, cell1374⟩
  refine ⟨?_, cell1373⟩
  refine ⟨?_, cell1372⟩
  refine ⟨?_, cell1371⟩
  refine ⟨?_, cell1370⟩
  refine ⟨?_, cell1369⟩
  refine ⟨?_, cell1368⟩
  trivial
private theorem cellPart1392 : PacketProofs (fun k => tangentCellPacketOK row low high bound 128 (128*(1392+k)) = true) 24 := by
  refine ⟨?_, cell1415⟩
  refine ⟨?_, cell1414⟩
  refine ⟨?_, cell1413⟩
  refine ⟨?_, cell1412⟩
  refine ⟨?_, cell1411⟩
  refine ⟨?_, cell1410⟩
  refine ⟨?_, cell1409⟩
  refine ⟨?_, cell1408⟩
  refine ⟨?_, cell1407⟩
  refine ⟨?_, cell1406⟩
  refine ⟨?_, cell1405⟩
  refine ⟨?_, cell1404⟩
  refine ⟨?_, cell1403⟩
  refine ⟨?_, cell1402⟩
  refine ⟨?_, cell1401⟩
  refine ⟨?_, cell1400⟩
  refine ⟨?_, cell1399⟩
  refine ⟨?_, cell1398⟩
  refine ⟨?_, cell1397⟩
  refine ⟨?_, cell1396⟩
  refine ⟨?_, cell1395⟩
  refine ⟨?_, cell1394⟩
  refine ⟨?_, cell1393⟩
  refine ⟨?_, cell1392⟩
  trivial
private theorem cellPart1416 : PacketProofs (fun k => tangentCellPacketOK row low high bound 128 (128*(1416+k)) = true) 24 := by
  refine ⟨?_, cell1439⟩
  refine ⟨?_, cell1438⟩
  refine ⟨?_, cell1437⟩
  refine ⟨?_, cell1436⟩
  refine ⟨?_, cell1435⟩
  refine ⟨?_, cell1434⟩
  refine ⟨?_, cell1433⟩
  refine ⟨?_, cell1432⟩
  refine ⟨?_, cell1431⟩
  refine ⟨?_, cell1430⟩
  refine ⟨?_, cell1429⟩
  refine ⟨?_, cell1428⟩
  refine ⟨?_, cell1427⟩
  refine ⟨?_, cell1426⟩
  refine ⟨?_, cell1425⟩
  refine ⟨?_, cell1424⟩
  refine ⟨?_, cell1423⟩
  refine ⟨?_, cell1422⟩
  refine ⟨?_, cell1421⟩
  refine ⟨?_, cell1420⟩
  refine ⟨?_, cell1419⟩
  refine ⟨?_, cell1418⟩
  refine ⟨?_, cell1417⟩
  refine ⟨?_, cell1416⟩
  trivial
private theorem cellPart1440 : PacketProofs (fun k => tangentCellPacketOK row low high bound 128 (128*(1440+k)) = true) 24 := by
  refine ⟨?_, cell1463⟩
  refine ⟨?_, cell1462⟩
  refine ⟨?_, cell1461⟩
  refine ⟨?_, cell1460⟩
  refine ⟨?_, cell1459⟩
  refine ⟨?_, cell1458⟩
  refine ⟨?_, cell1457⟩
  refine ⟨?_, cell1456⟩
  refine ⟨?_, cell1455⟩
  refine ⟨?_, cell1454⟩
  refine ⟨?_, cell1453⟩
  refine ⟨?_, cell1452⟩
  refine ⟨?_, cell1451⟩
  refine ⟨?_, cell1450⟩
  refine ⟨?_, cell1449⟩
  refine ⟨?_, cell1448⟩
  refine ⟨?_, cell1447⟩
  refine ⟨?_, cell1446⟩
  refine ⟨?_, cell1445⟩
  refine ⟨?_, cell1444⟩
  refine ⟨?_, cell1443⟩
  refine ⟨?_, cell1442⟩
  refine ⟨?_, cell1441⟩
  refine ⟨?_, cell1440⟩
  trivial
private theorem cellPart1464 : PacketProofs (fun k => tangentCellPacketOK row low high bound 128 (128*(1464+k)) = true) 24 := by
  refine ⟨?_, cell1487⟩
  refine ⟨?_, cell1486⟩
  refine ⟨?_, cell1485⟩
  refine ⟨?_, cell1484⟩
  refine ⟨?_, cell1483⟩
  refine ⟨?_, cell1482⟩
  refine ⟨?_, cell1481⟩
  refine ⟨?_, cell1480⟩
  refine ⟨?_, cell1479⟩
  refine ⟨?_, cell1478⟩
  refine ⟨?_, cell1477⟩
  refine ⟨?_, cell1476⟩
  refine ⟨?_, cell1475⟩
  refine ⟨?_, cell1474⟩
  refine ⟨?_, cell1473⟩
  refine ⟨?_, cell1472⟩
  refine ⟨?_, cell1471⟩
  refine ⟨?_, cell1470⟩
  refine ⟨?_, cell1469⟩
  refine ⟨?_, cell1468⟩
  refine ⟨?_, cell1467⟩
  refine ⟨?_, cell1466⟩
  refine ⟨?_, cell1465⟩
  refine ⟨?_, cell1464⟩
  trivial
private theorem cellPart1488 : PacketProofs (fun k => tangentCellPacketOK row low high bound 128 (128*(1488+k)) = true) 24 := by
  refine ⟨?_, cell1511⟩
  refine ⟨?_, cell1510⟩
  refine ⟨?_, cell1509⟩
  refine ⟨?_, cell1508⟩
  refine ⟨?_, cell1507⟩
  refine ⟨?_, cell1506⟩
  refine ⟨?_, cell1505⟩
  refine ⟨?_, cell1504⟩
  refine ⟨?_, cell1503⟩
  refine ⟨?_, cell1502⟩
  refine ⟨?_, cell1501⟩
  refine ⟨?_, cell1500⟩
  refine ⟨?_, cell1499⟩
  refine ⟨?_, cell1498⟩
  refine ⟨?_, cell1497⟩
  refine ⟨?_, cell1496⟩
  refine ⟨?_, cell1495⟩
  refine ⟨?_, cell1494⟩
  refine ⟨?_, cell1493⟩
  refine ⟨?_, cell1492⟩
  refine ⟨?_, cell1491⟩
  refine ⟨?_, cell1490⟩
  refine ⟨?_, cell1489⟩
  refine ⟨?_, cell1488⟩
  trivial
private theorem cellPart1512 : PacketProofs (fun k => tangentCellPacketOK row low high bound 128 (128*(1512+k)) = true) 24 := by
  refine ⟨?_, cell1535⟩
  refine ⟨?_, cell1534⟩
  refine ⟨?_, cell1533⟩
  refine ⟨?_, cell1532⟩
  refine ⟨?_, cell1531⟩
  refine ⟨?_, cell1530⟩
  refine ⟨?_, cell1529⟩
  refine ⟨?_, cell1528⟩
  refine ⟨?_, cell1527⟩
  refine ⟨?_, cell1526⟩
  refine ⟨?_, cell1525⟩
  refine ⟨?_, cell1524⟩
  refine ⟨?_, cell1523⟩
  refine ⟨?_, cell1522⟩
  refine ⟨?_, cell1521⟩
  refine ⟨?_, cell1520⟩
  refine ⟨?_, cell1519⟩
  refine ⟨?_, cell1518⟩
  refine ⟨?_, cell1517⟩
  refine ⟨?_, cell1516⟩
  refine ⟨?_, cell1515⟩
  refine ⟨?_, cell1514⟩
  refine ⟨?_, cell1513⟩
  refine ⟨?_, cell1512⟩
  trivial
private theorem cellPart1536 : PacketProofs (fun k => tangentCellPacketOK row low high bound 128 (128*(1536+k)) = true) 24 := by
  refine ⟨?_, cell1559⟩
  refine ⟨?_, cell1558⟩
  refine ⟨?_, cell1557⟩
  refine ⟨?_, cell1556⟩
  refine ⟨?_, cell1555⟩
  refine ⟨?_, cell1554⟩
  refine ⟨?_, cell1553⟩
  refine ⟨?_, cell1552⟩
  refine ⟨?_, cell1551⟩
  refine ⟨?_, cell1550⟩
  refine ⟨?_, cell1549⟩
  refine ⟨?_, cell1548⟩
  refine ⟨?_, cell1547⟩
  refine ⟨?_, cell1546⟩
  refine ⟨?_, cell1545⟩
  refine ⟨?_, cell1544⟩
  refine ⟨?_, cell1543⟩
  refine ⟨?_, cell1542⟩
  refine ⟨?_, cell1541⟩
  refine ⟨?_, cell1540⟩
  refine ⟨?_, cell1539⟩
  refine ⟨?_, cell1538⟩
  refine ⟨?_, cell1537⟩
  refine ⟨?_, cell1536⟩
  trivial
private theorem cellPart1560 : PacketProofs (fun k => tangentCellPacketOK row low high bound 128 (128*(1560+k)) = true) 24 := by
  refine ⟨?_, cell1583⟩
  refine ⟨?_, cell1582⟩
  refine ⟨?_, cell1581⟩
  refine ⟨?_, cell1580⟩
  refine ⟨?_, cell1579⟩
  refine ⟨?_, cell1578⟩
  refine ⟨?_, cell1577⟩
  refine ⟨?_, cell1576⟩
  refine ⟨?_, cell1575⟩
  refine ⟨?_, cell1574⟩
  refine ⟨?_, cell1573⟩
  refine ⟨?_, cell1572⟩
  refine ⟨?_, cell1571⟩
  refine ⟨?_, cell1570⟩
  refine ⟨?_, cell1569⟩
  refine ⟨?_, cell1568⟩
  refine ⟨?_, cell1567⟩
  refine ⟨?_, cell1566⟩
  refine ⟨?_, cell1565⟩
  refine ⟨?_, cell1564⟩
  refine ⟨?_, cell1563⟩
  refine ⟨?_, cell1562⟩
  refine ⟨?_, cell1561⟩
  refine ⟨?_, cell1560⟩
  trivial
private theorem cellPart1584 : PacketProofs (fun k => tangentCellPacketOK row low high bound 128 (128*(1584+k)) = true) 24 := by
  refine ⟨?_, cell1607⟩
  refine ⟨?_, cell1606⟩
  refine ⟨?_, cell1605⟩
  refine ⟨?_, cell1604⟩
  refine ⟨?_, cell1603⟩
  refine ⟨?_, cell1602⟩
  refine ⟨?_, cell1601⟩
  refine ⟨?_, cell1600⟩
  refine ⟨?_, cell1599⟩
  refine ⟨?_, cell1598⟩
  refine ⟨?_, cell1597⟩
  refine ⟨?_, cell1596⟩
  refine ⟨?_, cell1595⟩
  refine ⟨?_, cell1594⟩
  refine ⟨?_, cell1593⟩
  refine ⟨?_, cell1592⟩
  refine ⟨?_, cell1591⟩
  refine ⟨?_, cell1590⟩
  refine ⟨?_, cell1589⟩
  refine ⟨?_, cell1588⟩
  refine ⟨?_, cell1587⟩
  refine ⟨?_, cell1586⟩
  refine ⟨?_, cell1585⟩
  refine ⟨?_, cell1584⟩
  trivial
private theorem cellPart1608 : PacketProofs (fun k => tangentCellPacketOK row low high bound 128 (128*(1608+k)) = true) 24 := by
  refine ⟨?_, cell1631⟩
  refine ⟨?_, cell1630⟩
  refine ⟨?_, cell1629⟩
  refine ⟨?_, cell1628⟩
  refine ⟨?_, cell1627⟩
  refine ⟨?_, cell1626⟩
  refine ⟨?_, cell1625⟩
  refine ⟨?_, cell1624⟩
  refine ⟨?_, cell1623⟩
  refine ⟨?_, cell1622⟩
  refine ⟨?_, cell1621⟩
  refine ⟨?_, cell1620⟩
  refine ⟨?_, cell1619⟩
  refine ⟨?_, cell1618⟩
  refine ⟨?_, cell1617⟩
  refine ⟨?_, cell1616⟩
  refine ⟨?_, cell1615⟩
  refine ⟨?_, cell1614⟩
  refine ⟨?_, cell1613⟩
  refine ⟨?_, cell1612⟩
  refine ⟨?_, cell1611⟩
  refine ⟨?_, cell1610⟩
  refine ⟨?_, cell1609⟩
  refine ⟨?_, cell1608⟩
  trivial
private theorem cellPart1632 : PacketProofs (fun k => tangentCellPacketOK row low high bound 128 (128*(1632+k)) = true) 24 := by
  refine ⟨?_, cell1655⟩
  refine ⟨?_, cell1654⟩
  refine ⟨?_, cell1653⟩
  refine ⟨?_, cell1652⟩
  refine ⟨?_, cell1651⟩
  refine ⟨?_, cell1650⟩
  refine ⟨?_, cell1649⟩
  refine ⟨?_, cell1648⟩
  refine ⟨?_, cell1647⟩
  refine ⟨?_, cell1646⟩
  refine ⟨?_, cell1645⟩
  refine ⟨?_, cell1644⟩
  refine ⟨?_, cell1643⟩
  refine ⟨?_, cell1642⟩
  refine ⟨?_, cell1641⟩
  refine ⟨?_, cell1640⟩
  refine ⟨?_, cell1639⟩
  refine ⟨?_, cell1638⟩
  refine ⟨?_, cell1637⟩
  refine ⟨?_, cell1636⟩
  refine ⟨?_, cell1635⟩
  refine ⟨?_, cell1634⟩
  refine ⟨?_, cell1633⟩
  refine ⟨?_, cell1632⟩
  trivial
private theorem cellPart1656 : PacketProofs (fun k => tangentCellPacketOK row low high bound 128 (128*(1656+k)) = true) 24 := by
  refine ⟨?_, cell1679⟩
  refine ⟨?_, cell1678⟩
  refine ⟨?_, cell1677⟩
  refine ⟨?_, cell1676⟩
  refine ⟨?_, cell1675⟩
  refine ⟨?_, cell1674⟩
  refine ⟨?_, cell1673⟩
  refine ⟨?_, cell1672⟩
  refine ⟨?_, cell1671⟩
  refine ⟨?_, cell1670⟩
  refine ⟨?_, cell1669⟩
  refine ⟨?_, cell1668⟩
  refine ⟨?_, cell1667⟩
  refine ⟨?_, cell1666⟩
  refine ⟨?_, cell1665⟩
  refine ⟨?_, cell1664⟩
  refine ⟨?_, cell1663⟩
  refine ⟨?_, cell1662⟩
  refine ⟨?_, cell1661⟩
  refine ⟨?_, cell1660⟩
  refine ⟨?_, cell1659⟩
  refine ⟨?_, cell1658⟩
  refine ⟨?_, cell1657⟩
  refine ⟨?_, cell1656⟩
  trivial
private theorem cellPart1680 : PacketProofs (fun k => tangentCellPacketOK row low high bound 128 (128*(1680+k)) = true) 24 := by
  refine ⟨?_, cell1703⟩
  refine ⟨?_, cell1702⟩
  refine ⟨?_, cell1701⟩
  refine ⟨?_, cell1700⟩
  refine ⟨?_, cell1699⟩
  refine ⟨?_, cell1698⟩
  refine ⟨?_, cell1697⟩
  refine ⟨?_, cell1696⟩
  refine ⟨?_, cell1695⟩
  refine ⟨?_, cell1694⟩
  refine ⟨?_, cell1693⟩
  refine ⟨?_, cell1692⟩
  refine ⟨?_, cell1691⟩
  refine ⟨?_, cell1690⟩
  refine ⟨?_, cell1689⟩
  refine ⟨?_, cell1688⟩
  refine ⟨?_, cell1687⟩
  refine ⟨?_, cell1686⟩
  refine ⟨?_, cell1685⟩
  refine ⟨?_, cell1684⟩
  refine ⟨?_, cell1683⟩
  refine ⟨?_, cell1682⟩
  refine ⟨?_, cell1681⟩
  refine ⟨?_, cell1680⟩
  trivial
private theorem cellPart1704 : PacketProofs (fun k => tangentCellPacketOK row low high bound 128 (128*(1704+k)) = true) 24 := by
  refine ⟨?_, cell1727⟩
  refine ⟨?_, cell1726⟩
  refine ⟨?_, cell1725⟩
  refine ⟨?_, cell1724⟩
  refine ⟨?_, cell1723⟩
  refine ⟨?_, cell1722⟩
  refine ⟨?_, cell1721⟩
  refine ⟨?_, cell1720⟩
  refine ⟨?_, cell1719⟩
  refine ⟨?_, cell1718⟩
  refine ⟨?_, cell1717⟩
  refine ⟨?_, cell1716⟩
  refine ⟨?_, cell1715⟩
  refine ⟨?_, cell1714⟩
  refine ⟨?_, cell1713⟩
  refine ⟨?_, cell1712⟩
  refine ⟨?_, cell1711⟩
  refine ⟨?_, cell1710⟩
  refine ⟨?_, cell1709⟩
  refine ⟨?_, cell1708⟩
  refine ⟨?_, cell1707⟩
  refine ⟨?_, cell1706⟩
  refine ⟨?_, cell1705⟩
  refine ⟨?_, cell1704⟩
  trivial
private theorem cellPart1728 : PacketProofs (fun k => tangentCellPacketOK row low high bound 128 (128*(1728+k)) = true) 24 := by
  refine ⟨?_, cell1751⟩
  refine ⟨?_, cell1750⟩
  refine ⟨?_, cell1749⟩
  refine ⟨?_, cell1748⟩
  refine ⟨?_, cell1747⟩
  refine ⟨?_, cell1746⟩
  refine ⟨?_, cell1745⟩
  refine ⟨?_, cell1744⟩
  refine ⟨?_, cell1743⟩
  refine ⟨?_, cell1742⟩
  refine ⟨?_, cell1741⟩
  refine ⟨?_, cell1740⟩
  refine ⟨?_, cell1739⟩
  refine ⟨?_, cell1738⟩
  refine ⟨?_, cell1737⟩
  refine ⟨?_, cell1736⟩
  refine ⟨?_, cell1735⟩
  refine ⟨?_, cell1734⟩
  refine ⟨?_, cell1733⟩
  refine ⟨?_, cell1732⟩
  refine ⟨?_, cell1731⟩
  refine ⟨?_, cell1730⟩
  refine ⟨?_, cell1729⟩
  refine ⟨?_, cell1728⟩
  trivial
private theorem cellPart1752 : PacketProofs (fun k => tangentCellPacketOK row low high bound 128 (128*(1752+k)) = true) 24 := by
  refine ⟨?_, cell1775⟩
  refine ⟨?_, cell1774⟩
  refine ⟨?_, cell1773⟩
  refine ⟨?_, cell1772⟩
  refine ⟨?_, cell1771⟩
  refine ⟨?_, cell1770⟩
  refine ⟨?_, cell1769⟩
  refine ⟨?_, cell1768⟩
  refine ⟨?_, cell1767⟩
  refine ⟨?_, cell1766⟩
  refine ⟨?_, cell1765⟩
  refine ⟨?_, cell1764⟩
  refine ⟨?_, cell1763⟩
  refine ⟨?_, cell1762⟩
  refine ⟨?_, cell1761⟩
  refine ⟨?_, cell1760⟩
  refine ⟨?_, cell1759⟩
  refine ⟨?_, cell1758⟩
  refine ⟨?_, cell1757⟩
  refine ⟨?_, cell1756⟩
  refine ⟨?_, cell1755⟩
  refine ⟨?_, cell1754⟩
  refine ⟨?_, cell1753⟩
  refine ⟨?_, cell1752⟩
  trivial
private theorem cellPart1776 : PacketProofs (fun k => tangentCellPacketOK row low high bound 128 (128*(1776+k)) = true) 24 := by
  refine ⟨?_, cell1799⟩
  refine ⟨?_, cell1798⟩
  refine ⟨?_, cell1797⟩
  refine ⟨?_, cell1796⟩
  refine ⟨?_, cell1795⟩
  refine ⟨?_, cell1794⟩
  refine ⟨?_, cell1793⟩
  refine ⟨?_, cell1792⟩
  refine ⟨?_, cell1791⟩
  refine ⟨?_, cell1790⟩
  refine ⟨?_, cell1789⟩
  refine ⟨?_, cell1788⟩
  refine ⟨?_, cell1787⟩
  refine ⟨?_, cell1786⟩
  refine ⟨?_, cell1785⟩
  refine ⟨?_, cell1784⟩
  refine ⟨?_, cell1783⟩
  refine ⟨?_, cell1782⟩
  refine ⟨?_, cell1781⟩
  refine ⟨?_, cell1780⟩
  refine ⟨?_, cell1779⟩
  refine ⟨?_, cell1778⟩
  refine ⟨?_, cell1777⟩
  refine ⟨?_, cell1776⟩
  trivial
private theorem cellPart1800 : PacketProofs (fun k => tangentCellPacketOK row low high bound 128 (128*(1800+k)) = true) 24 := by
  refine ⟨?_, cell1823⟩
  refine ⟨?_, cell1822⟩
  refine ⟨?_, cell1821⟩
  refine ⟨?_, cell1820⟩
  refine ⟨?_, cell1819⟩
  refine ⟨?_, cell1818⟩
  refine ⟨?_, cell1817⟩
  refine ⟨?_, cell1816⟩
  refine ⟨?_, cell1815⟩
  refine ⟨?_, cell1814⟩
  refine ⟨?_, cell1813⟩
  refine ⟨?_, cell1812⟩
  refine ⟨?_, cell1811⟩
  refine ⟨?_, cell1810⟩
  refine ⟨?_, cell1809⟩
  refine ⟨?_, cell1808⟩
  refine ⟨?_, cell1807⟩
  refine ⟨?_, cell1806⟩
  refine ⟨?_, cell1805⟩
  refine ⟨?_, cell1804⟩
  refine ⟨?_, cell1803⟩
  refine ⟨?_, cell1802⟩
  refine ⟨?_, cell1801⟩
  refine ⟨?_, cell1800⟩
  trivial
private theorem cellPart1824 : PacketProofs (fun k => tangentCellPacketOK row low high bound 128 (128*(1824+k)) = true) 24 := by
  refine ⟨?_, cell1847⟩
  refine ⟨?_, cell1846⟩
  refine ⟨?_, cell1845⟩
  refine ⟨?_, cell1844⟩
  refine ⟨?_, cell1843⟩
  refine ⟨?_, cell1842⟩
  refine ⟨?_, cell1841⟩
  refine ⟨?_, cell1840⟩
  refine ⟨?_, cell1839⟩
  refine ⟨?_, cell1838⟩
  refine ⟨?_, cell1837⟩
  refine ⟨?_, cell1836⟩
  refine ⟨?_, cell1835⟩
  refine ⟨?_, cell1834⟩
  refine ⟨?_, cell1833⟩
  refine ⟨?_, cell1832⟩
  refine ⟨?_, cell1831⟩
  refine ⟨?_, cell1830⟩
  refine ⟨?_, cell1829⟩
  refine ⟨?_, cell1828⟩
  refine ⟨?_, cell1827⟩
  refine ⟨?_, cell1826⟩
  refine ⟨?_, cell1825⟩
  refine ⟨?_, cell1824⟩
  trivial
private theorem cellPart1848 : PacketProofs (fun k => tangentCellPacketOK row low high bound 128 (128*(1848+k)) = true) 24 := by
  refine ⟨?_, cell1871⟩
  refine ⟨?_, cell1870⟩
  refine ⟨?_, cell1869⟩
  refine ⟨?_, cell1868⟩
  refine ⟨?_, cell1867⟩
  refine ⟨?_, cell1866⟩
  refine ⟨?_, cell1865⟩
  refine ⟨?_, cell1864⟩
  refine ⟨?_, cell1863⟩
  refine ⟨?_, cell1862⟩
  refine ⟨?_, cell1861⟩
  refine ⟨?_, cell1860⟩
  refine ⟨?_, cell1859⟩
  refine ⟨?_, cell1858⟩
  refine ⟨?_, cell1857⟩
  refine ⟨?_, cell1856⟩
  refine ⟨?_, cell1855⟩
  refine ⟨?_, cell1854⟩
  refine ⟨?_, cell1853⟩
  refine ⟨?_, cell1852⟩
  refine ⟨?_, cell1851⟩
  refine ⟨?_, cell1850⟩
  refine ⟨?_, cell1849⟩
  refine ⟨?_, cell1848⟩
  trivial
private theorem cellPart1872 : PacketProofs (fun k => tangentCellPacketOK row low high bound 128 (128*(1872+k)) = true) 24 := by
  refine ⟨?_, cell1895⟩
  refine ⟨?_, cell1894⟩
  refine ⟨?_, cell1893⟩
  refine ⟨?_, cell1892⟩
  refine ⟨?_, cell1891⟩
  refine ⟨?_, cell1890⟩
  refine ⟨?_, cell1889⟩
  refine ⟨?_, cell1888⟩
  refine ⟨?_, cell1887⟩
  refine ⟨?_, cell1886⟩
  refine ⟨?_, cell1885⟩
  refine ⟨?_, cell1884⟩
  refine ⟨?_, cell1883⟩
  refine ⟨?_, cell1882⟩
  refine ⟨?_, cell1881⟩
  refine ⟨?_, cell1880⟩
  refine ⟨?_, cell1879⟩
  refine ⟨?_, cell1878⟩
  refine ⟨?_, cell1877⟩
  refine ⟨?_, cell1876⟩
  refine ⟨?_, cell1875⟩
  refine ⟨?_, cell1874⟩
  refine ⟨?_, cell1873⟩
  refine ⟨?_, cell1872⟩
  trivial
private theorem cellPart1896 : PacketProofs (fun k => tangentCellPacketOK row low high bound 128 (128*(1896+k)) = true) 24 := by
  refine ⟨?_, cell1919⟩
  refine ⟨?_, cell1918⟩
  refine ⟨?_, cell1917⟩
  refine ⟨?_, cell1916⟩
  refine ⟨?_, cell1915⟩
  refine ⟨?_, cell1914⟩
  refine ⟨?_, cell1913⟩
  refine ⟨?_, cell1912⟩
  refine ⟨?_, cell1911⟩
  refine ⟨?_, cell1910⟩
  refine ⟨?_, cell1909⟩
  refine ⟨?_, cell1908⟩
  refine ⟨?_, cell1907⟩
  refine ⟨?_, cell1906⟩
  refine ⟨?_, cell1905⟩
  refine ⟨?_, cell1904⟩
  refine ⟨?_, cell1903⟩
  refine ⟨?_, cell1902⟩
  refine ⟨?_, cell1901⟩
  refine ⟨?_, cell1900⟩
  refine ⟨?_, cell1899⟩
  refine ⟨?_, cell1898⟩
  refine ⟨?_, cell1897⟩
  refine ⟨?_, cell1896⟩
  trivial
theorem cellAll : PacketProofs (fun k => tangentCellPacketOK row low high bound 128 (128*k) = true) 1920 :=
  (appendPackets (appendPackets (appendPackets (appendPackets (appendPackets (appendPackets (appendPackets (appendPackets (appendPackets (appendPackets (appendPackets (appendPackets (appendPackets (appendPackets (appendPackets (appendPackets (appendPackets (appendPackets (appendPackets (appendPackets (appendPackets (appendPackets (appendPackets (appendPackets (appendPackets (appendPackets (appendPackets (appendPackets (appendPackets (appendPackets (appendPackets (appendPackets (appendPackets (appendPackets (appendPackets (appendPackets (appendPackets (appendPackets (appendPackets (appendPackets (appendPackets (appendPackets (appendPackets (appendPackets (appendPackets (appendPackets (appendPackets (appendPackets (appendPackets (appendPackets (appendPackets (appendPackets (appendPackets (appendPackets (appendPackets (appendPackets (appendPackets (appendPackets (appendPackets (appendPackets (appendPackets (appendPackets (appendPackets (appendPackets (appendPackets (appendPackets (appendPackets (appendPackets (appendPackets (appendPackets (appendPackets (appendPackets (appendPackets (appendPackets (appendPackets (appendPackets (appendPackets (appendPackets (appendPackets cellPart0 cellPart24) cellPart48) cellPart72) cellPart96) cellPart120) cellPart144) cellPart168) cellPart192) cellPart216) cellPart240) cellPart264) cellPart288) cellPart312) cellPart336) cellPart360) cellPart384) cellPart408) cellPart432) cellPart456) cellPart480) cellPart504) cellPart528) cellPart552) cellPart576) cellPart600) cellPart624) cellPart648) cellPart672) cellPart696) cellPart720) cellPart744) cellPart768) cellPart792) cellPart816) cellPart840) cellPart864) cellPart888) cellPart912) cellPart936) cellPart960) cellPart984) cellPart1008) cellPart1032) cellPart1056) cellPart1080) cellPart1104) cellPart1128) cellPart1152) cellPart1176) cellPart1200) cellPart1224) cellPart1248) cellPart1272) cellPart1296) cellPart1320) cellPart1344) cellPart1368) cellPart1392) cellPart1416) cellPart1440) cellPart1464) cellPart1488) cellPart1512) cellPart1536) cellPart1560) cellPart1584) cellPart1608) cellPart1632) cellPart1656) cellPart1680) cellPart1704) cellPart1728) cellPart1752) cellPart1776) cellPart1800) cellPart1824) cellPart1848) cellPart1872) cellPart1896)
end Favard.CoarseTangent368458
