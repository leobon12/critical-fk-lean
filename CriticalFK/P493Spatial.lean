import CriticalFK.P493Readouts
import CriticalFK.P493LoopTrace
import CriticalFK.P493Charts

/-! Borel spatial tests for a coded frame and a compact unresolved set. -/
noncomputable section
open Set MeasureTheory Topology TopologicalSpace
open scoped Classical ENNReal NNReal
namespace CriticalFK.P493
open S48 ST3

local instance : MeasurableSpace (Closeds Sphere) := borel _
local instance : BorelSpace (Closeds Sphere) := ⟨rfl⟩

variable {X : Type} [MeasurableSpace X] {D : S08.Filling}

def framePatch (F : Frame D) (t : ST1.Flag (ST4.size F.cap.index)) : C(ST1.Triangle, Sphere) :=
  ⟨fun z => F.place (spot F.cap t z), F.place.continuous.comp
    (continuous_quot_mk.comp (continuous_const.prodMk continuous_id))⟩

theorem measurable_framePatch (F : Frame D) (t : ST1.Flag (ST4.size F.cap.index)) :
    Measurable fun p : FrameCode F => framePatch (p.frame F) t := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro z
  exact measurable_frame_eval F (spot F.cap t z)

theorem measurable_boundaryNear (F : Frame D) (f : X → FrameCode F) (hf : Measurable f)
    (y : X → LoopDisk) (hy : Measurable y) (ε : ℝ) :
    MeasurableSet {x | BoundaryNear ε ((f x).frame F) (y x)} := by
  unfold BoundaryNear
  dsimp only [FrameCode.frame]
  apply measurable_all
  intro i
  apply measurable_all
  intro s
  apply measurable_all
  intro t
  apply measurable_const_imp
  exact (((measurable_framePatch F t).comp hf).prodMk
    (OnePoint.continuous_coe.measurable.comp ((measurable_disk_label (i / D.1)).comp hy)))
    (isOpen_boundary_test (K := ST1.Triangle) ε).measurableSet

theorem measurable_flagsNear (F : Frame D) (f : X → FrameCode F) (hf : Measurable f)
    (R : X → Set ℂ) (K : X → Closeds Sphere) (hK : Measurable K)
    (hR : ∀ x, (K x : Set Sphere) = OnePoint.some '' R x) (ε : ℝ) :
    MeasurableSet {x | FlagsNear ε {R x} ((f x).frame F)} := by
  change MeasurableSet {x | ∀ t : ST1.Flag (ST4.size F.cap.index),
    (∀ p q, framePatch ((f x).frame F) t p ∈ closedDisc →
      framePatch ((f x).frame F) t q ∈ closedDisc →
      dist (framePatch ((f x).frame F) t p) (framePatch ((f x).frame F) t q) < ε) ∨
    InsideOne ε {R x} (range (framePatch ((f x).frame F) t) ∩ closedDisc)}
  apply measurable_all
  intro t
  have ht := (measurable_framePatch F t).comp hf
  have h1 := ht (isOpen_small_test (K := ST1.Triangle) ε).measurableSet
  have h2 := (ht.prodMk hK) (isOpen_inside_side_test (K := ST1.Triangle) ε).measurableSet
  convert h1.union h2 using 1
  ext x
  simp only [mem_ofPred_eq, mem_union, mem_preimage, Function.comp_apply]
  apply or_congr Iff.rfl
  rw [insideOne_singleton_iff, ← hR x]
  constructor
  · intro h z hz
    exact h ⟨⟨z, rfl⟩, hz⟩
  · rintro h _ ⟨⟨z, rfl⟩, hz⟩
    exact h z hz

def loopsTest (ε : ℝ) (R : Set ℂ) (F : Frame D) (y : LoopDisk) : Prop :=
  ∃ (A : Set (S09.SourceLoop (capSample F.cap))) (B : Set (Occurrence y.2)) (e : A ≃ B),
    capLoop F.cap ∉ A ∧
    (∀ i : A, dLoop (loopOf (F.tour i.val)) (occurrenceLoop (e i).val) < ε ∧
      |(S03.bluePerimeter (ST1.representative F.cap.sample.1) i.val : ℝ) / D.1 -
        loopLength (y.1.1.1, occurrenceLoop (e i).val)| < ε ∧
      |(S03.redPerimeter (ST1.representative F.cap.sample.1) i.val : ℝ) / D.1 -
        loopLength (y.1.1.1, occurrenceLoop (e i).val)| < ε) ∧
    (∀ i, i ∉ A → i ≠ capLoop F.cap →
      (loopOf (F.tour i)).diameter < ε ∨ InsideOne ε {R} (range (F.tour i))) ∧
    ∀ j, j ∉ B → (occurrenceLoop j).diameter < ε ∨ InsideOne ε {R} (occurrenceLoop j).trace

theorem loopsTest_iff (ε : ℝ) (R : Set ℂ) (F : Frame D) {y : LoopDisk}
    (hy : RegularDisk y) : loopsTest ε R F y ↔ LoopsNear ε {R} F y := by
  have he (j : Occurrence y.2) : loopLength (y.1.1.1, occurrenceLoop j) =
      cutLength y.1.1 (occurrenceLoop j) :=
    loopLength_eq (hy.2.2.2.2.1.1 j) (hy.2.2.2.2.2 j)
  simp only [loopsTest, LoopsNear, he]

theorem measurable_loopsTest (F : Frame D) (f : X → FrameCode F) (hf : Measurable f)
    (y : X → LoopDisk) (hy : Measurable y) (R : X → Set ℂ)
    (K : X → Closeds Sphere) (hK : Measurable K)
    (hR : ∀ x, (K x : Set Sphere) = OnePoint.some '' R x) (ε : ℝ) :
    MeasurableSet {x | loopsTest ε (R x) ((f x).frame F) (y x)} := by
  have := ST3.loop_polish
  have ht (i : S09.SourceLoop (capSample F.cap)) := (measurable_frame_tour F i).comp hf
  have hl (i : S09.SourceLoop (capSample F.cap)) := loopOf_continuous.measurable.comp (ht i)
  have hlen : Measurable fun p : X × Loop => loopLength ((y p.1).1.1.1, p.2) :=
    measurable_loopLength.comp ((hy.fst.fst.fst.comp measurable_fst).prodMk measurable_snd)
  refine measurableSet_partialMatching (fun x => (y x).2) hy.snd (capLoop F.cap)
    (fun x i η => dLoop (loopOf (((f x).frame F).tour i)) η < ε ∧
      |(S03.bluePerimeter (ST1.representative F.cap.sample.1) i : ℝ) / D.1 -
        loopLength ((y x).1.1.1, η)| < ε ∧
      |(S03.redPerimeter (ST1.representative F.cap.sample.1) i : ℝ) / D.1 -
        loopLength ((y x).1.1.1, η)| < ε)
    (fun x η => η.diameter < ε ∨ InsideOne ε {R x} η.trace)
    (fun x i => (loopOf (((f x).frame F).tour i)).diameter < ε ∨
      InsideOne ε {R x} (range (((f x).frame F).tour i))) ?_ ?_ ?_
  · intro i
    exact (measurableSet_lt ((hl i).comp measurable_fst |>.dist measurable_snd) measurable_const).inter
      ((measurableSet_lt ((measurable_const.sub hlen).abs) measurable_const).inter
        (measurableSet_lt ((measurable_const.sub hlen).abs) measurable_const))
  · have hi := ((continuous_loopTrace.measurable.comp measurable_snd).prodMk
      (hK.comp measurable_fst)) (isOpen_closeds_inside ε).measurableSet
    convert (measurableSet_lt (P140.loop_diameter_continuous.measurable.comp measurable_snd)
      measurable_const).union hi using 1
    ext p
    simp only [mem_ofPred_eq, mem_union, mem_preimage, Function.comp_apply]
    rw [insideOne_singleton_iff, ← hR p.1]
    rfl
  · intro i
    have hi := (((continuous_compactRange.measurable.comp (ht i))).prodMk hK)
      (isOpen_closeds_inside ε).measurableSet
    convert (measurableSet_lt (P140.loop_diameter_continuous.measurable.comp (hl i))
      measurable_const).union hi using 1
    ext x
    simp only [mem_ofPred_eq, mem_union, mem_preimage, Function.comp_apply]
    rw [insideOne_singleton_iff, ← hR x]
    rfl

#print axioms measurable_flagsNear
#print axioms measurable_loopsTest
end CriticalFK.P493
