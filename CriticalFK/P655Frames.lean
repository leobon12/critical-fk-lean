import CriticalFK.P493Spatial
import CriticalFK.P484View
import CriticalFK.P484Open
import CriticalFK.P70FlagHausdorff
import CriticalFK.S48DefsFan

/-! P655: Borel tests for a frame and a countable family of unresolved compact sets; projection to the sample. -/
noncomputable section
open Set MeasureTheory Topology TopologicalSpace
open scoped Classical ENNReal NNReal
namespace CriticalFK.P655
open S48 ST3 P493

local instance closedsMS_frames : MeasurableSpace (Closeds Sphere) := borel _
local instance closedsBS_frames : BorelSpace (Closeds Sphere) := ⟨rfl⟩

variable {X I : Type} [MeasurableSpace X] [Countable I] {D : S08.Filling}

omit [Countable I] in
theorem inside_range (ε : ℝ) (R : I → Set ℂ) (S : Set Sphere) :
    InsideOne ε (range R) S ↔ ∃ i, S ⊆ Metric.thickening ε (OnePoint.some '' R i) := by
  simp only [← insideOne_singleton_iff]
  simp only [InsideOne, mem_singleton_iff, exists_eq_left, exists_range_iff]

theorem measurable_flags (F : Frame D) (f : X → FrameCode F) (hf : Measurable f)
    (R : I → X → Set ℂ) (K : I → X → Closeds Sphere) (hK : ∀ i, Measurable (K i))
    (hR : ∀ i x, (K i x : Set Sphere) = OnePoint.some '' R i x) (ε : ℝ) :
    MeasurableSet {x | FlagsNear ε (range fun i => R i x) ((f x).frame F)} := by
  change MeasurableSet {x | ∀ t : ST1.Flag (ST4.size F.cap.index),
    (∀ p q, framePatch ((f x).frame F) t p ∈ closedDisc →
      framePatch ((f x).frame F) t q ∈ closedDisc →
      dist (framePatch ((f x).frame F) t p) (framePatch ((f x).frame F) t q) < ε) ∨
    InsideOne ε (range fun i => R i x) (range (framePatch ((f x).frame F) t) ∩ closedDisc)}
  apply measurable_all
  intro t
  have ht := (measurable_framePatch F t).comp hf
  have h1 := ht (isOpen_small_test (K := ST1.Triangle) ε).measurableSet
  have h2 := MeasurableSet.iUnion fun i => (ht.prodMk (hK i)) (isOpen_inside_side_test (K := ST1.Triangle) ε).measurableSet
  convert h1.union h2 using 1
  ext x
  simp only [mem_ofPred_eq, mem_union, mem_preimage, Function.comp_apply, mem_iUnion]
  apply or_congr Iff.rfl
  rw [inside_range]
  refine exists_congr fun i => ?_
  rw [← hR i x]
  constructor
  · intro h z hz
    exact h ⟨⟨z, rfl⟩, hz⟩
  · rintro h _ ⟨⟨z, rfl⟩, hz⟩
    exact h z hz

/-- `LoopsNear` with the Borel reading of the lengths. -/
def loopsFam (ε : ℝ) (𝒦 : Set (Set ℂ)) (F : Frame D) (y : LoopDisk) : Prop :=
  ∃ (A : Set (S09.SourceLoop (capSample F.cap))) (B : Set (Occurrence y.2)) (e : A ≃ B),
    capLoop F.cap ∉ A ∧
    (∀ i : A, dLoop (loopOf (F.tour i.val)) (occurrenceLoop (e i).val) < ε ∧
      |(S03.bluePerimeter (ST1.representative F.cap.sample.1) i.val : ℝ) / D.1 -
        loopLength (y.1.1.1, occurrenceLoop (e i).val)| < ε ∧
      |(S03.redPerimeter (ST1.representative F.cap.sample.1) i.val : ℝ) / D.1 -
        loopLength (y.1.1.1, occurrenceLoop (e i).val)| < ε) ∧
    (∀ i, i ∉ A → i ≠ capLoop F.cap →
      (loopOf (F.tour i)).diameter < ε ∨ InsideOne ε 𝒦 (range (F.tour i))) ∧
    ∀ j, j ∉ B → (occurrenceLoop j).diameter < ε ∨ InsideOne ε 𝒦 (occurrenceLoop j).trace

theorem loopsFam_iff (ε : ℝ) (𝒦 : Set (Set ℂ)) (F : Frame D) {y : LoopDisk}
    (hy : RegularDisk y) : loopsFam ε 𝒦 F y ↔ LoopsNear ε 𝒦 F y := by
  have he (j : Occurrence y.2) : loopLength (y.1.1.1, occurrenceLoop j) =
      cutLength y.1.1 (occurrenceLoop j) :=
    loopLength_eq (hy.2.2.2.2.1.1 j) (hy.2.2.2.2.2 j)
  simp only [loopsFam, LoopsNear, he]

theorem measurable_loops (F : Frame D) (f : X → FrameCode F) (hf : Measurable f)
    (y : X → LoopDisk) (hy : Measurable y) (R : I → X → Set ℂ)
    (K : I → X → Closeds Sphere) (hK : ∀ i, Measurable (K i))
    (hR : ∀ i x, (K i x : Set Sphere) = OnePoint.some '' R i x) (ε : ℝ) :
    MeasurableSet {x | loopsFam ε (range fun i => R i x) ((f x).frame F) (y x)} := by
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
    (fun x η => η.diameter < ε ∨ InsideOne ε (range fun i => R i x) η.trace)
    (fun x i => (loopOf (((f x).frame F).tour i)).diameter < ε ∨
      InsideOne ε (range fun i => R i x) (range (((f x).frame F).tour i))) ?_ ?_ ?_
  · intro i
    exact (measurableSet_lt ((hl i).comp measurable_fst |>.dist measurable_snd) measurable_const).inter
      ((measurableSet_lt ((measurable_const.sub hlen).abs) measurable_const).inter
        (measurableSet_lt ((measurable_const.sub hlen).abs) measurable_const))
  · have hi := MeasurableSet.iUnion fun i => ((continuous_loopTrace.measurable.comp measurable_snd).prodMk
      ((hK i).comp measurable_fst)) (isOpen_closeds_inside ε).measurableSet
    convert (measurableSet_lt (P140.loop_diameter_continuous.measurable.comp measurable_snd)
      measurable_const).union hi using 1
    ext p
    simp only [mem_ofPred_eq, mem_union, mem_preimage, Function.comp_apply, mem_iUnion]
    rw [inside_range]
    refine or_congr Iff.rfl (exists_congr fun i => ?_)
    rw [← hR i p.1]
    rfl
  · intro i
    have hi := MeasurableSet.iUnion fun k => (((continuous_compactRange.measurable.comp (ht i))).prodMk (hK k))
      (isOpen_closeds_inside ε).measurableSet
    convert (measurableSet_lt (P140.loop_diameter_continuous.measurable.comp (hl i))
      measurable_const).union hi using 1
    ext x
    simp only [mem_ofPred_eq, mem_union, mem_preimage, Function.comp_apply, mem_iUnion]
    rw [inside_range]
    refine or_congr Iff.rfl (exists_congr fun k => ?_)
    rw [← hR k x]
    rfl

/-- Nearness in space of one coded frame. -/
theorem measurable_space (F : Frame D) (f : X → FrameCode F) (hf : Measurable f)
    (y : X → LoopDisk) (hy : Measurable y) (R : I → X → Set ℂ)
    (K : I → X → Closeds Sphere) (hK : ∀ i, Measurable (K i))
    (hR : ∀ i x, (K i x : Set Sphere) = OnePoint.some '' R i x) (ε : ℝ) :
    MeasurableSet {x | BoundaryNear ε ((f x).frame F) (y x) ∧ FlagsNear ε (range fun i => R i x) ((f x).frame F) ∧
      loopsFam ε (range fun i => R i x) ((f x).frame F) (y x)} :=
  (measurable_boundaryNear F f hf y hy ε).inter
    ((measurable_flags F f hf R K hK hR ε).inter (measurable_loops F f hf y hy R K hK hR ε))

theorem measurable_area_near (F : Frame D) (f : X → FrameCode F) (hf : Measurable f)
    (y : X → LoopDisk) (hy : Measurable y) {ε : ℝ} (hε : 0 ≤ ε) :
    MeasurableSet {x | AreaNear ε ∅ ((f x).frame F) (y x)} := by
  have hA := measurableSet_area_bound_of_measurable _ _ ((measurable_frameArea F).comp hf) (measurable_limitArea.comp hy)
    (fun _ : X => (⊥ : Closeds Sphere)) measurable_const hε
  change MeasurableSet {x | ∀ S : Set Sphere, IsClosed S →
      ((f x).frame F).area (S \ Metric.thickening ε ((⊥ : Closeds Sphere) : Set Sphere)) ≤
        ((y x).area.map OnePoint.some) (Metric.thickening ε S) + ENNReal.ofReal ε} at hA
  simpa only [AreaNear, Closeds.coe_bot, image_empty] using hA

/-- A compact part of the capped sphere is placed near a moving compact set: a Borel relation. -/
theorem measurable_cell_near (F : Frame D) (f : X → FrameCode F) (hf : Measurable f) {A : Set (Cap F.cap)} (hA : IsCompact A)
    (K : X → Closeds Sphere) (hK : Measurable K) (ε : ℝ) :
    MeasurableSet {x | ∀ p ∈ A, ((f x).frame F).place p ∈ Metric.thickening ε (K x : Set Sphere)} := by
  have ht : T2Space (Cap F.cap) := P70.flagSphere_t2 (ST1.representative F.cap.sample.1).1.val
  have : CompactSpace A := isCompact_iff_compactSpace.1 hA
  have hm : Measurable fun x => (⟨fun p : A => ((f x).frame F).place (show Cap F.cap from p),
      ((f x).frame F).place.continuous.comp continuous_subtype_val⟩ : C(A, Sphere)) :=
    ContinuousMap.measurable_iff_eval.mpr fun p => (measurable_frame_eval F p).comp hf
  convert (hm.prodMk hK) (isOpen_inside_test (K := A) ε).measurableSet using 1
  ext x
  simp only [mem_ofPred_eq, mem_preimage, ContinuousMap.coe_mk, Subtype.forall]

/-- **Projection.** Frames with a given cap which pass Borel tests exist on an event, up to null sets. -/
theorem null_frames (μ : Measure X) [SFinite μ] (J : I01.JoinedDisk D.1 D.2)
    (y : X → LoopDisk) (hy : Measurable y) (R : I → X → Set ℂ)
    (K : I → X → Closeds Sphere) (hK : ∀ i, Measurable (K i))
    (hR : ∀ i x, (K i x : Set Sphere) = OnePoint.some '' R i x)
    (hreg : ∀ᵐ x ∂μ, RegularDisk (y x)) (ε : ℝ) (P : X → Frame D → Prop)
    (hP : ∀ F : Frame D, F.cap = J → MeasurableSet {p : X × FrameCode F | P p.1 (p.2.frame F)}) :
    NullMeasurableSet {x | ∃ G : Frame D, G.cap = J ∧ SpatialNear ε (range fun i => R i x) G (y x) ∧ P x G} μ := by
  by_cases h : ∃ F : Frame D, F.cap = J
  · obtain ⟨F, rfl⟩ := h
    have hm := (measurable_space F (Prod.snd : X × FrameCode F → FrameCode F) measurable_snd
      (y ∘ Prod.fst) (hy.comp measurable_fst) (fun i => R i ∘ Prod.fst)
      (fun i => K i ∘ Prod.fst) (fun i => (hK i).comp measurable_fst) (fun i p => hR i p.1) ε).inter (hP F rfl)
    have hp := MoT.Pf.S18_N7m.nullMeasurableSet_proj μ hm
    apply hp.congr
    filter_upwards [hreg] with x hx
    apply propext
    constructor
    · rintro ⟨p, ⟨h1, h2, h3⟩, h4⟩
      exact ⟨p.frame F, rfl, ⟨h1, h2, (loopsFam_iff _ _ _ hx).1 h3⟩, h4⟩
    · rintro ⟨G, hc, ⟨h1, h2, h3⟩, h4⟩
      obtain ⟨p, rfl⟩ := frameCode_surjective F G hc
      exact ⟨p, ⟨h1, h2, (loopsFam_iff _ _ _ hx).2 h3⟩, h4⟩
  · have : {x | ∃ G : Frame D, G.cap = J ∧ SpatialNear ε (range fun i => R i x) G (y x) ∧ P x G} = ∅ := by
      ext x
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      exact fun ⟨G, hG, _⟩ => h ⟨G, hG⟩
    rw [this]; exact .empty

/-! The cells of embedded disks are compact. -/

theorem compact_cell {n : ℕ+} {M : ST1.Decorated n} (C : I01.EmbeddedDisk M) : IsCompact C.cell := by
  have hc (t : ST1.Flag n) : Continuous (ST1.flagInclusion M.1.val t) :=
    continuous_quot_mk.comp (continuous_const.prodMk continuous_id)
  have hb (i : Fin 3) : IsCompact {p : ST1.Triangle | ST1.barycentric p i = 0} := by
    refine IsClosed.isCompact ?_
    have : Continuous fun p : ST1.Triangle => ST1.barycentric p i := by
      unfold ST1.barycentric
      fin_cases i <;> simp <;> fun_prop
    exact isClosed_eq this continuous_const
  refine (IsCompact.union ?_ ?_).union ?_
  · exact (Set.toFinite C.flags).isCompact_biUnion fun t _ => isCompact_range (hc t)
  · refine isCompact_iUnion fun a => ?_
    unfold I01.tutteSideTrace
    split
    · exact (hb 1).image (hc _)
    · exact ((hb _).image (hc _)).union ((hb _).image (hc _))
  · by_cases h : C.filling.1 = 0
    · simp [h]
    · simp [h]

end CriticalFK.P655
#print axioms CriticalFK.P655.null_frames
#print axioms CriticalFK.P655.compact_cell
