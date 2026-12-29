import CriticalFK.P972Outline
import CriticalFK.P104Geo

/-! Identification of the geometric fork in the actual marked disk. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P972
open S05 S07 P474

theorem rebase_of : Rebase := by
  intro d g n ch hraw
  obtain ⟨hcut, hindex, rfl⟩ := P100.raw_iff.1 hraw
  exact ⟨P100.recd 2 d g (rationalPoint n),
    P100.raw_iff.2 ⟨hcut, hindex, rfl⟩, rfl, rfl⟩

theorem boundaryTarget_of : BoundaryTarget := by
  intro d e g h hd he hg hh n f t hraw hcomp hy
  obtain ⟨hcut, -, rfl⟩ := P100.raw_iff.1 hraw
  obtain ⟨q, hq, hy⟩ := hy
  have hchart := hcut.chart hd hg
  have hclosure : e.2 ∈ closure (bornRegion d g (rationalPoint n)) := by
    rw [← hy]
    exact hchart.bdry hq
  have hoff : e.2 ∉ parentTrace e h '' Icc 0 t := by
    rintro ⟨u, -, hu⟩
    exact P112.trace_ne he hh u hu
  obtain ⟨ε, hε, hball⟩ :=
    Metric.isOpen_iff.1 (P104.trace_closed hh t).isOpen_compl e.2 hoff
  have hcap : P104.cap e.2 ε ⊆ targetComponent e h t :=
    P104.cap_sub he.2.1 (P112.target_spec he hh t) hε
      (fun z hz => ⟨hz.1, hball hz.2⟩)
  obtain ⟨z, hz, hdist⟩ := Metric.mem_closure_iff.1 hclosure ε hε
  have hzt : z ∈ targetComponent e h t :=
    hcap ⟨hcut.sub hz, by simpa only [Metric.mem_ball, dist_comm] using hdist⟩
  have hU : IsComp (complementAt e h t) (bornRegion d g (rationalPoint n)) := by
    rw [← hcomp]
    exact hcut.comp
  change componentChart (bornRegion d g (rationalPoint n)) '' IGBlueprint.D = _
  exact hchart.bij.image_eq.trans
    (P112.comp_eq hU (P112.target_spec he hh t).1 hz hzt)

/-- A geometric fork is a raw fork in the actual marked disk, and its child
chart parametrizes precisely the other branch's target component. -/
theorem Gap1_of : CriticalFK.P930.Gap1 :=
  Gap1_of_outline rebase_of boundaryTarget_of

end CriticalFK.P972
