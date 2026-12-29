import CriticalFK.P607Match
import CriticalFK.P607CutReach

/-! A visit to an old-side raw pocket is a visit to an official S44 cell. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.P607
open S44 S49 P468 P467 P25 MoT.S13C0 MoT.S16RB

theorem raw_old_cover {x : Duo} {ω : Om} (ht : TreeOK x) (hr : RawLines x ω)
    {s : Side} {e : Bool} {k : ℕ} {ν : Nd} {z : ℂ}
    (hs : cutState ν = .bead s e) (hz : cuttingTree.on z ((s,k)::ν) ω) :
    ∃ j : Side × List ℕ, (x,z) ∈ At j.1 j.2 := by
  obtain ⟨σ,v,a,hn,hphase,hv,ha,he⟩ := raw_bead_match ht hr ν s e hs hz.1.1
  have hl := normalized_line hn hv (bead_ok ht hv).g0 ha he
    (by rw [← hphase]; exact hr.2 ν s e hs hz.1.1)
  have hsplit : cuttingTree.S ν = beadSplit s e := by
    simp [cuttingTree,hs,PrefixState.split]
  have hoks : ω ν ∈ oks (wl (beadValues s e) (s.sign*lm4) (beadOrientation e))
      (wr (beadValues s e) (s.sign*lm4) (beadOrientation e)) (s,k) := by
    simpa only [hsplit,beadSplit,std] using hz.1.2
  obtain ⟨p,hp,hF⟩ := pocket_piece hoks
  obtain ⟨j,w,b,hw,hb,hew⟩ := matching_step ht hv hp ha he hl
  refine ⟨(s,σ),w,cell_of_piece ht hn hv hw,?_⟩
  have hew' : ∀ u ∈ H, w.chart (pt u) = cuttingTree.ch ((s,k)::ν) ω (pt (b*u)) := by
    intro u hu
    simpa only [Tr.ch,hsplit,beadSplit,std,hF] using hew u hu
  rw [scaled_region hb hew']
  exact hz.2

end CriticalFK.P607
#print axioms CriticalFK.P607.raw_old_cover
