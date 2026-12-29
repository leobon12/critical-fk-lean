import CriticalFK.P769
import CriticalFK.P732
import CriticalFK.P1719Main
import CriticalFK.P1943Ray
import CriticalFK.P637Inputs
import CriticalFK.P149PathEvent
import CriticalFK.P463Transport
import CriticalFK.P463Chart
import CriticalFK.P463Close
import CriticalFK.P464Grid
import CriticalFK.P464Stop
import CriticalFK.P465Fresh
import CriticalFK.P465Signs
import CriticalFK.P466Target
import CriticalFK.P466Restart
import CriticalFK.P466Fork
import CriticalFK.P467Link
import CriticalFK.P467Beads
import CriticalFK.P467Family
import CriticalFK.P467Scale
import CriticalFK.P467Cells
import CriticalFK.P468Final
import CriticalFK.P469Final
import CriticalFK.P471Final
import CriticalFK.P471Approach
import CriticalFK.P766Final
import CriticalFK.P200Removal
import CriticalFK.P202Disk
import CriticalFK.P1577Sphere
import CriticalFK.P801Section6

/-! H27 (reader): the route of P766 and Proposition 6.1 with EVERY hypothesis discharged. Each theorem below has no hypothesis, so there is no circle and
each named step is proved with the text it has now. -/

namespace CriticalFK.H27

theorem u61a : S43.U6_1a := P201.U6_1a_new
theorem trunk : S44.Q13_trunk := P460.Q13_trunk_of
theorem loops : S44.Q13_loops := P460.Q13_loops_of u61a
theorem meet : S44.Q13_meet := P460.Q13_meet_of u61a
theorem crit : S44.CritMap_exists := P1719.critMap
theorem tour : S44.TourUnique := P1943.tour_unique
theorem transport : S44.Q13_transport := P463.Q13_transport_of
theorem chart : S44.Q13_chart := P463.Q13_chart_of u61a
theorem readM : S44.CriticalReadout_measurable := P463.CriticalReadout_measurable_of crit
theorem link : S44.Q14_link := P467.Q14_link_of
theorem scale : S44.Q14_scale := P467.Q14_scale_of
theorem beads : S44.Q14_beads := P467.Q14_beads_of P637.second_cut
theorem family : S44.Q14_family := P467.Q14_family_of P637.second_cut
theorem cells : S44.Q14_cells := P467.Q14_cells_of P637.second_cut
theorem pair : S42.Q12_pair := P732.pair_law
theorem dense : S44.Q13_dense := P469.Q13_dense_of meet beads family pair
theorem grid : S44.Q13_grid := P464.Q13_grid_of transport crit trunk loops dense u61a
theorem stop : S44.Q13_stop := P464.Q13_stop_of transport grid
theorem signs : S44.Q13_signs := P465.Q13_signs_of transport crit trunk loops dense grid u61a
theorem u61as : S43.U6_1a_signs := P201.U6_1a_signs_of signs
theorem fresh : S44.Q13_fresh := P465.Q13_fresh_of transport crit trunk loops grid u61a
theorem target : S44.Q13_target := P466.Q13_target_of crit loops trunk transport chart
theorem restart : S44.Q13_restart := P466.Q13_restart_of u61a crit trunk loops meet transport chart stop
theorem fork : S44.Q13_fork := P466.Q13_fork_of crit loops trunk transport target restart
theorem children : S44.Q15_children := P468.Q15_children_of crit loops link beads scale transport
theorem roots : S44.Q15_roots := P468.Q15_roots_of crit loops link beads scale transport

/-- The path of the jumps comes first: its law, then the remaining disks, then the stored path. -/
theorem hyp : P766.J.Hyp :=
  P766.hyp_of fork fresh transport loops meet dense trunk crit tour link beads family scale pair cells children roots P149.L5_5a_of readM
theorem gap3 : P469.Gap3 := P766.Gap3_hyp hyp roots
theorem q14_times : S44.Q14_times := P766.Q14_times_hyp hyp
theorem q14_pass : S44.Q14_pass := P766.Q14_pass_hyp hyp
theorem lengths : S44.Q15_lengths :=
  P469.Q15_lengths_of crit loops fork fresh transport meet dense trunk tour link beads family scale pair cells children roots P149.L5_5a_of readM
theorem path : S44.Q15_path := P469.Q15_path_of crit link beads family scale pair children lengths P149.L5_5a_of
theorem marked : S44.Q15_marked := P469.Q15_marked_of link beads family scale pair cells children roots lengths path
theorem approach : S44.Q17_approach := P471.Q17_approach_of target transport
theorem clock : S44.Q17_clock := P471.Q17_clock_of crit readM transport dense fork path q14_times approach
theorem law : S44.Q17_law := P471.Q17_law_of crit readM transport dense path marked q14_times approach clock

theorem mobius : S43.WholePlaneMobius := P801.WholePlaneMobius_of u61a u61as chart fresh transport crit trunk loops dense
theorem sphere : S02.CLE4SphereLaw := P1577.CLE4SphereLaw_of (P801.WholePlane_of u61a u61as) mobius
theorem disk : S10.U6_1c_disk := P202.U6_1c_disk_of u61a
theorem u61b : S10.U6_1b := P801.U6_1b_of u61a u61as chart fresh transport crit trunk loops dense sphere disk P200.U6_1c_removal_of
theorem u61h : S10.U6_1h := P801.U6_1h_of u61a u61as sphere u61b disk P200.U6_1c_removal_of
theorem local61 : S10.P6_1_local := P801.P6_1_local_of u61a u61as chart fresh transport crit trunk loops dense sphere disk P200.U6_1c_removal_of u61b u61h
theorem geometry61 : S10.P6_1_geometry :=
  P801.P6_1_geometry_of u61a u61as chart fresh transport crit trunk loops dense sphere disk P200.U6_1c_removal_of u61b u61h

end CriticalFK.H27

#print axioms CriticalFK.H27.gap3
#print axioms CriticalFK.H27.q14_times
#print axioms CriticalFK.H27.q14_pass
#print axioms CriticalFK.H27.lengths
#print axioms CriticalFK.H27.path
#print axioms CriticalFK.H27.marked
#print axioms CriticalFK.H27.law
#print axioms CriticalFK.H27.u61b
#print axioms CriticalFK.H27.local61
#print axioms CriticalFK.H27.geometry61
