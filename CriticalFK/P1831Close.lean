import CriticalFK.P1831From
import CriticalFK.P1830Close
import CriticalFK.P1862Close
import CriticalFK.P1826
import CriticalFK.P1827Final
import CriticalFK.P1828
import CriticalFK.P1829
import CriticalFK.P1858
import CriticalFK.P1859
import CriticalFK.P1860
import CriticalFK.P1861
import CriticalFK.P1863
import CriticalFK.P1864

/-! Unit 8.7, parts (c) and (e): every piece of the plans P704, P1830, P1831, P1832, P1862 and P1869 put in. Two hypotheses stay:
`Installed` (the clause of K13 on the exploration) and `P704.Gap8` (free area marks, `P1833.Gap8_of` after the correction K43). -/
namespace CriticalFK.P1831

/-- The named earlier statements which the pieces use. -/
structure Uses : Prop where
  tree : CriticalFK.S48.TreeExists
  fan : CriticalFK.S48.FanTheorem
  sphere : CriticalFK.S02.CLE4SphereLaw
  main : CriticalFK.S02.T1_1
  whole : CriticalFK.S08.P5_9
  walls : CriticalFK.S10.P6_1
  disk : CriticalFK.S10.U6_1c_disk
  removal : CriticalFK.S10.U6_1c_removal
  first : CriticalFK.S10.U6_1a
  full : CriticalFK.S10.U6_2a
  closed : CriticalFK.S10.L6_5
  line : CriticalFK.S10.P5_7_line
  first' : CriticalFK.S43.U6_1a
  signs : CriticalFK.S43.U6_1a_signs
  plane : CriticalFK.S43.WholePlane
  mobius : CriticalFK.S43.WholePlaneMobius
  limit4 : CriticalFK.S04.L4_4_limit
  law3 : CriticalFK.S07.P5_3
  law3' : CriticalFK.S44.P5_3
  law7 : CriticalFK.S07.P5_7_repaired
  law7' : CriticalFK.S44.P5_7
  law7a : CriticalFK.S07.P5_7a
  mixed : CriticalFK.S44.P5_3_mixed
  dense : CriticalFK.S44.Q13_dense
  clock : CriticalFK.S44.Q17_clock
  fork : CriticalFK.S44.Q13_fork
  map : CriticalFK.S44.CritMap_exists
  trunk : CriticalFK.S44.Q13_trunk
  loops : CriticalFK.S44.Q13_loops
  meet : CriticalFK.S44.Q13_meet
  layer : CriticalFK.S44.Q13_layer
  jumps : CriticalFK.S44.R_jumpNodes
  readout : CriticalFK.S44.CriticalReadout_measurable
  law17 : CriticalFK.S44.Q17_law
  extreme : CriticalFK.S01.P2_9

theorem treeSettled_of (u : Uses) (hX : Installed) : TreeSettled :=
  treeSettled_of_P1832 (P1869.clause_of_installed hX) (P1858.Gap1_of u.tree u.fan u.main u.sphere u.whole) (P1859.Gap2_of u.tree u.fan)
    (P1860.Gap3_of u.law3 u.law3' u.law7 u.mixed u.dense u.clock u.tree u.fan) P1861.Gap4_of
    (P1862.Gap5_of u.sphere u.limit4 u.whole u.walls u.disk u.removal u.first' u.signs u.first u.full u.closed u.line u.law7a u.law3' u.mixed
      u.dense u.clock u.fork u.map u.trunk u.loops u.meet u.readout u.law17)
    (P1863.Gap6_of u.law3' u.loops u.meet u.dense u.clock) (P1864.Gap7_of u.sphere u.whole u.walls u.jumps u.layer u.signs)

theorem sampler_of (u : Uses) (hX : Installed) : Gap5' :=
  P1830.Gap5'_of u.sphere u.whole u.tree u.fan u.law3 u.law3' u.law7 u.law7' u.mixed u.dense u.clock u.walls u.disk u.removal u.first' u.signs
    (P1869.clause_of_installed hX)

theorem U8_7c_of (u : Uses) (hf : CriticalFK.I01.FieldInputMeasurable) (hP : CriticalFK.I01.P8_5_surface) (hL : CriticalFK.S16.L8_6) (hE : S03.E3_1a) (hE' : S03.E3_1b)
    (hC : S09.P5_16) (hA : S09.P5_17) (g8 : P704.Gap8) (hX : Installed) : I01.U8_7c_actual :=
  U8_7c_plan hf hP hL u.walls hE hE' hC hA (P1826.Gap1_of u.whole u.plane u.mobius) (P1827.Gap2_of u.signs u.sphere u.whole)
    (P1828.Gap3_of u.tree u.fan u.extreme u.sphere u.whole) P1829.Gap4_of (sampler_of u hX) g8 hX (treeSettled_of u hX)

theorem U8_7e_of (u : Uses) (hf : CriticalFK.I01.FieldInputMeasurable) (hP : CriticalFK.I01.P8_5_surface) (hL : CriticalFK.S16.L8_6) (hE : S03.E3_1a) (hE' : S03.E3_1b)
    (hC : S09.P5_16) (hA : S09.P5_17) (g8 : P704.Gap8) (hX : Installed) : I01.U8_7e_actual :=
  U8_7e_plan hf hP hL u.walls hE hE' hC hA (P1826.Gap1_of u.whole u.plane u.mobius) (P1827.Gap2_of u.signs u.sphere u.whole)
    (P1828.Gap3_of u.tree u.fan u.extreme u.sphere u.whole) P1829.Gap4_of (sampler_of u hX) g8 hX (treeSettled_of u hX)

end CriticalFK.P1831
#print axioms CriticalFK.P1831.U8_7c_of
#print axioms CriticalFK.P1831.U8_7e_of
