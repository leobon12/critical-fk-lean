import CriticalFK.P766Switch
import CriticalFK.P766KSep
import CriticalFK.P470Dil

/-!

Order of the proofs: the law and the marked law of the path of the jumps (`jumpPath_of`, `jumpMarked_of`); the length of the old boundary at a cut
(`K.sepCut_steps`); the proof of P470 for this path (`JTimes_of`, `JPass_of`); the raw split at every stable time (`Raw.Gap9_of`); so the stored path is almost
surely the path of the jumps (`length_cut`, `length_input`), and the three statements follow. None of `Q15_lengths`, `Q15_path`, `Q15_marked`, `Q14_times`,
`Q14_pass` is used. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P766
open S44 J

/-- **All facts used by the port**, from named steps. -/
theorem hyp_of (hfork : Q13_fork) (hfresh : Q13_fresh) (htrans : Q13_transport) (hloops : Q13_loops) (hmeet : Q13_meet) (hdense : Q13_dense) (htrunk : Q13_trunk)
    (hcrit : CritMap_exists) (htour : TourUnique) (hL : Q14_link) (hB : Q14_beads) (hF : Q14_family) (hScale : Q14_scale) (h12 : S42.Q12_pair)
    (hCells : Q14_cells) (hC : Q15_children) (hR : Q15_roots) (hPol : S07.L5_5a) (hRead : S44.CriticalReadout_measurable) : J.Hyp :=
  have hJ := JumpLengths_of hcrit hloops hL hB hF hScale h12 hC hR
  have hP := jumpPath_of hRead hJ hL hB hF hScale h12 hC hPol
  have hM := jumpMarked_of hJ hL hB hF hScale h12 hCells hC hR
  ⟨hfork, hfresh, htrans, hloops, hmeet, hdense, htrunk, hcrit, hP, hM, K.sepCut_steps hJ hP hM hcrit hloops hL hB hScale hC, hScale, hRead,
    P470.ae_allScale htrunk hcrit htour⟩

/-- **`P469.Gap3`**: the stored length path is the path of the nested lengths. -/
theorem Gap3_of (hfork : Q13_fork) (hfresh : Q13_fresh) (htrans : Q13_transport) (hloops : Q13_loops) (hmeet : Q13_meet) (hdense : Q13_dense) (htrunk : Q13_trunk)
    (hcrit : CritMap_exists) (htour : TourUnique) (hL : Q14_link) (hB : Q14_beads) (hF : Q14_family) (hScale : Q14_scale) (h12 : S42.Q12_pair)
    (hCells : Q14_cells) (hC : Q15_children) (hR : Q15_roots) (hPol : S07.L5_5a) (hRead : S44.CriticalReadout_measurable) : CriticalFK.P469.Gap3 :=
  Gap3_hyp (hyp_of hfork hfresh htrans hloops hmeet hdense htrunk hcrit htour hL hB hF hScale h12 hCells hC hR hPol hRead) hR

/-- **`S44.Q14_times`** -/
theorem Q14_times_of (hfork : Q13_fork) (hfresh : Q13_fresh) (htrans : Q13_transport) (hloops : Q13_loops) (hmeet : Q13_meet) (hdense : Q13_dense) (htrunk : Q13_trunk)
    (hcrit : CritMap_exists) (htour : TourUnique) (hL : Q14_link) (hB : Q14_beads) (hF : Q14_family) (hScale : Q14_scale) (h12 : S42.Q12_pair)
    (hCells : Q14_cells) (hC : Q15_children) (hR : Q15_roots) (hPol : S07.L5_5a) (hRead : S44.CriticalReadout_measurable) : CriticalFK.S44.Q14_times :=
  Q14_times_hyp (hyp_of hfork hfresh htrans hloops hmeet hdense htrunk hcrit htour hL hB hF hScale h12 hCells hC hR hPol hRead)

/-- **`S44.Q14_pass`** -/
theorem Q14_pass_of (hfork : Q13_fork) (hfresh : Q13_fresh) (htrans : Q13_transport) (hloops : Q13_loops) (hmeet : Q13_meet) (hdense : Q13_dense) (htrunk : Q13_trunk)
    (hcrit : CritMap_exists) (htour : TourUnique) (hL : Q14_link) (hB : Q14_beads) (hF : Q14_family) (hScale : Q14_scale) (h12 : S42.Q12_pair)
    (hCells : Q14_cells) (hC : Q15_children) (hR : Q15_roots) (hPol : S07.L5_5a) (hRead : S44.CriticalReadout_measurable) : CriticalFK.S44.Q14_pass :=
  Q14_pass_hyp (hyp_of hfork hfresh htrans hloops hmeet hdense htrunk hcrit htour hL hB hF hScale h12 hCells hC hR hPol hRead)

end CriticalFK.P766

#print axioms CriticalFK.P766.Gap3_of
#print axioms CriticalFK.P766.Q14_times_of
#print axioms CriticalFK.P766.Q14_pass_of
