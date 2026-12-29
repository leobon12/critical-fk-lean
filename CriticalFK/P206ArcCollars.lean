import CriticalFK.P206SideDomains
import CriticalFK.P204Slit
import IGBlueprint.Lib.N30_2CountableCutoffs
import IGBlueprint.Lib.N79_1TwoGraphs

/-! A countable collar exhaustion for compact observed arcs. -/
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open InteractingSLE.Sobolev
namespace CriticalFK.P206
open S10 Lib.N30_2CountableCutoffs

abbrev RationalWindow := Finset (ℚ × ℚ × ℚ)
abbrev CollarIndex := {i : RationalWindow × RationalWindow × RationalWindow //
  (points (ratUnion i.2.1)).Nonempty ∧
  closure (points (ratUnion i.1)) ⊆ points (ratUnion i.2.1) ∧
  closure (points (ratUnion i.2.1)) ⊆ points (ratUnion i.2.2)}

def collarInner (i : CollarIndex) : Window := ratUnion i.1.1
def collarMiddle (i : CollarIndex) : Window := ratUnion i.1.2.1
def collarOuter (i : CollarIndex) : Window := ratUnion i.1.2.2

theorem compact_finiteTrace {a : Curve} (hp : pole ∉ a.trace) :
    IsCompact a.finiteTrace := by
  apply OnePoint.isOpenEmbedding_coe.isEmbedding.isInducing.isCompact_preimage_iff
    (show a.trace ⊆ range pt from fun z hz =>
      ⟨value z, Lib.N46_1.pt_value (fun he => hp (he ▸ hz))⟩) |>.mpr
  exact isCompact_Icc.image (Lib.N17_2Window.continuous_run a)

theorem trace_eq_image_finiteTrace {a : Curve} (hp : pole ∉ a.trace) :
    a.trace = pt '' a.finiteTrace := by
  ext z
  constructor
  · intro hz
    have he : pt (value z) = z := Lib.N46_1.pt_value (fun he => hp (he ▸ hz))
    exact ⟨value z, he.symm ▸ hz, he⟩
  · rintro ⟨w, hw, rfl⟩; exact hw

def arcCollarSet (i : CollarIndex) : Set ArcData :=
  {a | a.arc.trace ⊆ pt '' closure (points (collarInner i))}

theorem measurableSet_arcCollarSet (i : CollarIndex) :
    MeasurableSet (arcCollarSet i) :=
  measurable_arcCode.fst (Lib.N79_1Graphs.measurableSet_trace_subset
    ((isCompact_closure_ratUnion i.1.1).image OnePoint.continuous_coe).isClosed)

theorem arcCollarSet_contained (i : CollarIndex) {a : ArcData}
    (ha : a ∈ arcCollarSet i) : a.arc.trace ⊆ onSphere (collarMiddle i) :=
  ha.trans (image_mono i.2.2.1)

theorem exists_arc_collar {a : ArcData} {W : S10.Wall} {s : Side}
    (hp : pole ∉ a.arc.trace) (ha : a.arc.trace ⊆ W.side s) :
    ∃ i : CollarIndex, a ∈ arcCollarSet i ∧
      closure (points (collarOuter i)) ⊆ points (sideWindow W s) := by
  have hk := compact_finiteTrace hp
  have hsub : a.arc.finiteTrace ⊆ points (sideWindow W s) := by
    rw [points_side]; exact preimage_mono ha
  obtain ⟨i, hi, hiU⟩ := exists_ratNeighborhood hk (sideWindow W s).isOpen hsub
  obtain ⟨j, hij, hjU⟩ := exists_ratNeighborhood
    (isCompact_closure_ratUnion i) (sideWindow W s).isOpen hiU
  obtain ⟨k, hjk, hkU⟩ := exists_ratNeighborhood
    (isCompact_closure_ratUnion j) (sideWindow W s).isOpen hjU
  have hne : (points (ratUnion j)).Nonempty := by
    have hstart : a.arc.start ∈ a.arc.trace := ⟨0, by simp, rfl⟩
    obtain ⟨z, hz, -⟩ := (trace_eq_image_finiteTrace hp).subset hstart
    exact ⟨z, hij (subset_closure (hi hz))⟩
  refine ⟨⟨(i, j, k), hne, hij, hjk⟩, ?_, hkU⟩
  change a.arc.trace ⊆ pt '' closure (points (ratUnion i))
  rw [trace_eq_image_finiteTrace hp]
  exact image_mono (hi.trans subset_closure)

end CriticalFK.P206
