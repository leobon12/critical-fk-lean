import CriticalFK.P42Area
import CriticalFK.P42FullRadius
import MoT.S03A1BZG

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P42
open CriticalFK.S01 MoT MoT.Anc MoT.S03F1 MoT.S03F2 MoT.S03A1A MoT.S03A1B

/-- Subcritical circle chaos, including convergence in probability over all radii. -/
theorem U2_1_Subcritical_of : CriticalFK.S01.U2_1_Subcritical := by
  intro z r _
  refine ⟨disk_gff z r, fun γ hγ => ?_⟩
  refine ⟨((MoT.S03A2M.choice_borel γ).1 _).1, area_properties z r hγ, ?_,
    fun V f hf => disk_covariance z r hγ V f hf⟩
  have hZ := (MoT.S03S2.gff_iff_zb.1 (disk_gff z r)).2
  have hG := zb_gauss hZ
  have e : zbK z r = bulkKer (fun z' w => -1 * zbg z r z' w) := by
    funext z' w
    rw [zbK_eq]
    unfold bulkKer
    ring
  rw [e] at hG
  exact circle_inProbability hγ
    ((lip_zbg fun w hw => mem_ballWin.1 hw).mul (-1)) hG measurable_id

#print axioms U2_1_Subcritical_of
end CriticalFK.P42
