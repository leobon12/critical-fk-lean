import CriticalFK.P766
import CriticalFK.P764
import CriticalFK.P765Clock

/-! P766: what stands after the proposed change of `S05.lengthReadout`. Everything here has the one equation
`lengthReadout_two` as a premise; it is NOT a theorem for the present text of `S05DefsRun.lean`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P766
open S44 P469

/-- The change of the definition: at the critical value the length path is read from the cut disks. -/
def NewReading : Prop := ∀ (d : S05.MarkedD) (g : S05.Geometry), S05.lengthReadout 2 d g = jumpReadout 2 d g

/-- **`P469.Gap3` with its old text**, after the change. -/
theorem Gap3_after (lengthReadout_two : NewReading) (h1 : Gap1) (hR : Q15_roots) : Gap3 := by
  intro hL hB hF hScale h12 hC c s hs
  filter_upwards [Gap3R_of hL hB hF hScale h12 hC c s hs, h1 hL hB hF hScale h12 hC hR c s hs] with u hu hb
  filter_upwards [hu, hb] with w hw hb v hf hreg hclock hdur
  rw [lengthReadout_two]
  exact hw v hf hreg (hb v hf hreg) hclock hdur

/-- **`P469.Gap3`** from the change and named steps only (`P469.Gap1` is proved in P764). -/
theorem Gap3_of_reading (lengthReadout_two : NewReading) (hM : CritMap_exists) (hO : Q13_loops) (hR : Q15_roots) : Gap3 :=
  Gap3_after lengthReadout_two (P764.Gap1_of hM hO) hR

/-- `Q15_lengths` for the proposed reading, from named steps only: no change of a definition is used. -/
theorem JumpLengths_of (hM : CritMap_exists) (hO : Q13_loops) (hL : Q14_link) (hB : Q14_beads) (hF : Q14_family) (hScale : Q14_scale)
    (h12 : S42.Q12_pair) (hC : Q15_children) (hR : Q15_roots) : JumpLengths :=
  JumpLengths_plan (P764.Gap1_of hM hO) P765.Gap2_of hL hB hF hScale h12 hC hR

/-- **`S44.Q15_lengths`** from the change and named steps only. -/
theorem Q15_lengths_after (lengthReadout_two : NewReading) (hM : CritMap_exists) (hO : Q13_loops) (hL : Q14_link) (hB : Q14_beads)
    (hF : Q14_family) (hScale : Q14_scale) (h12 : S42.Q12_pair) (hC : Q15_children) (hR : Q15_roots) : Q15_lengths :=
  Q15_lengths_of_reading lengthReadout_two (JumpLengths_of hM hO hL hB hF hScale h12 hC hR)

end CriticalFK.P766

#print axioms CriticalFK.P766.Gap3_of_reading
#print axioms CriticalFK.P766.JumpLengths_of
#print axioms CriticalFK.P766.Q15_lengths_after
