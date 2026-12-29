import CriticalFK.P491RingSizes
import CriticalFK.P491ChildComparison

/-! Reading the limiting loop decomposition in a single level. -/
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped Classical
namespace CriticalFK.P491
open S48 ST3

variable {Ω : Type} [MeasurableSpace Ω] {T : TreeSpace Ω} {ω : Ω} {L : LevelData}

abbrev PositiveJump (T : TreeSpace Ω) (ω : Ω) :=
  {j : ℕ // ∃ d, T.piece ω j = some d ∧ d.positive = true}
abbrev PresentJump (T : TreeSpace Ω) (ω : Ω) := {j : ℕ // (T.piece ω j).isSome}
abbrev LevelLoopIndex (T : TreeSpace Ω) (ω : Ω) :=
  PositiveJump T ω ⊕ (Σ j : PresentJump T ω, Occurrence (T.disk (T.shift j.val ω)).2)

lemma level_split (hL : Level T ω L) : LoopsSplit (T.step ω) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,h⟩ := hL.2.2.2.1
  exact h

def limitLoops (hL : Level T ω L) : LevelLoopIndex T ω ≃ Occurrence (T.disk ω).2 :=
  (level_split hL).choose

lemma limitLoops_positive (hL : Level T ω L) (j : PositiveJump T ω)
    {d : S05.PinchDisk S05.D} (hj : T.piece ω j = some d) :
    occurrenceLoop (limitLoops hL (.inl j)) = loopOf (jumpTour (piece_jordan hL.2.2.2.1 hj)) ∧
    cutLength (T.disk ω).1.1 (occurrenceLoop (limitLoops hL (.inl j))) = d.perimeter := by
  have hh := (level_split hL).choose_spec.1 j d hj
  refine ⟨simple_trace_unique (hL.2.2.2.1.1.2.2.2.2.1.1 _) ?_ ?_,hh.2⟩
  · exact ⟨_,rfl,jumpTour_injective _⟩
  · rw [trace_loopOf]
    exact hh.1.trans (jumpTour_trace _).symm

lemma limitLoops_child (hL : Level T ω L) (j : PresentJump T ω)
    (i : Occurrence (T.disk (T.shift j.val ω)).2) {d : S05.PinchDisk S05.D}
    (hj : T.piece ω j = some d) :
    (occurrenceLoop (limitLoops hL (.inr ⟨j,i⟩))).trace =
      (fun z => OnePoint.some (T.map ω j z)) '' {z : ℂ | OnePoint.some z ∈ (occurrenceLoop i).trace} ∧
    cutLength (T.disk ω).1.1 (occurrenceLoop (limitLoops hL (.inr ⟨j,i⟩))) =
      d.perimeter * cutLength (T.disk (T.shift j.val ω)).1.1 (occurrenceLoop i) :=
  (level_split hL).choose_spec.2 j i d hj

lemma level_map_injective (hL : Level T ω L) {j : ℕ} (hj : (T.piece ω j).isSome) :
    InjOn (T.map ω j) (ball 0 1) := by
  obtain ⟨d,hd⟩ := Option.isSome_iff_exists.mp hj
  exact (hL.2.2.2.1.2.2.2.2.2.2.2.2.2.1 j d hd).2.2.1.2.1

lemma limitLoops_child_tour (hL : Level T ω L) (j : PresentJump T ω)
    (i : Occurrence (T.disk (T.shift j.val ω)).2) :
    ∃ (η : ParametrizedLoop) (hη : range η ⊆ closedDisc),
      Function.Injective η ∧ loopOf η = occurrenceLoop i ∧
      loopOf (chartTour (T.shut ω j) η hη) = occurrenceLoop (limitLoops hL (.inr ⟨j,i⟩)) := by
  have hreg := hL.2.2.2.2.1 j.val
  obtain ⟨η,he,hi⟩ := hreg.2.2.2.2.1.1 i
  have hopen : range η ⊆ OnePoint.some '' ball (0 : ℂ) 1 := by
    rw [← trace_loopOf,he]; exact hreg.2.2.2.2.2 i
  have hd := hopen.trans open_disc_closed
  obtain ⟨d,hj⟩ := Option.isSome_iff_exists.mp j.property
  exact ⟨η,hd,hi,he,chartTour_eq (T.shut ω j) (level_map_injective hL j.property)
    η hd hopen hi (hL.2.2.2.1.1.2.2.2.2.1.1 _) (by
      rw [(limitLoops_child hL j i hj).1,← he,trace_loopOf]; rfl)⟩

end CriticalFK.P491
