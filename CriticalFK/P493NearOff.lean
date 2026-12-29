import CriticalFK.P493Spatial
import CriticalFK.P493Caps
import CriticalFK.S48StatementsSphere
import MoT.Pf.S18_N7ma

/-! Projection of the Borel frame relation proves R0. -/
noncomputable section
open Set MeasureTheory Topology TopologicalSpace
open scoped Classical ENNReal NNReal
namespace CriticalFK.P493
open S48 ST3

local instance : MeasurableSpace (Closeds Sphere) := borel _
local instance : BorelSpace (Closeds Sphere) := ⟨rfl⟩

variable {X : Type} [MeasurableSpace X] {D : S08.Filling}

def nearOffTest (ε : ℝ) (R : Set ℂ) (F : Frame D) (y : LoopDisk) : Prop :=
  (BoundaryNear ε F y ∧ FlagsNear ε {R} F ∧ loopsTest ε R F y) ∧
    AreaNear ε R F y ∧ AreaBack ε R F y

theorem nearOffTest_iff (ε : ℝ) (R : Set ℂ) (F : Frame D) {y : LoopDisk}
    (hy : RegularDisk y) : nearOffTest ε R F y ↔
      SpatialNear ε {R} F y ∧ AreaNear ε R F y ∧ AreaBack ε R F y := by
  simp only [nearOffTest, SpatialNear, loopsTest_iff ε R F hy]

theorem measurable_nearOffTest (F : Frame D) (f : X → FrameCode F) (hf : Measurable f)
    (y : X → LoopDisk) (hy : Measurable y) (R : X → Set ℂ)
    (K : X → Closeds Sphere) (hK : Measurable K)
    (hR : ∀ x, (K x : Set Sphere) = OnePoint.some '' R x) {ε : ℝ} (hε : 0 ≤ ε) :
    MeasurableSet {x | nearOffTest ε (R x) ((f x).frame F) (y x)} := by
  have hμ := (measurable_frameArea F).comp hf
  have hν := measurable_limitArea.comp hy
  have hA := measurableSet_area_bound_of_measurable _ _ hμ hν K hK hε
  have hB := measurableSet_area_bound_of_measurable _ _ hν hμ K hK hε
  have hA' : MeasurableSet {x | AreaNear ε (R x) ((f x).frame F) (y x)} := by
    change MeasurableSet {x | ∀ S : Set Sphere, IsClosed S →
      ((f x).frame F).area (S \ Metric.thickening ε (K x : Set Sphere)) ≤
        ((y x).area.map OnePoint.some) (Metric.thickening ε S) + ENNReal.ofReal ε} at hA
    simpa only [AreaNear, hR] using hA
  have hB' : MeasurableSet {x | AreaBack ε (R x) ((f x).frame F) (y x)} := by
    change MeasurableSet {x | ∀ S : Set Sphere, IsClosed S →
      ((y x).area.map OnePoint.some) (S \ Metric.thickening ε (K x : Set Sphere)) ≤
        ((f x).frame F).area (Metric.thickening ε S) + ENNReal.ofReal ε} at hB
    simpa only [AreaBack, hR] using hB
  exact ((measurable_boundaryNear F f hf y hy ε).inter
    ((measurable_flagsNear F f hf R K hK hR ε).inter
      (measurable_loopsTest F f hf y hy R K hK hR ε))).inter (hA'.inter hB')

theorem nullMeasurable_fixed_cap (μ : Measure X) [SFinite μ] (F : Frame D)
    (y : X → LoopDisk) (hy : Measurable y) (R : X → Set ℂ)
    (K : X → Closeds Sphere) (hK : Measurable K)
    (hR : ∀ x, (K x : Set Sphere) = OnePoint.some '' R x)
    (hreg : ∀ᵐ x ∂μ, RegularDisk (y x)) {ε : ℝ} (hε : 0 ≤ ε) :
    NullMeasurableSet {x | ∃ G : Frame D, G.cap = F.cap ∧
      SpatialNear ε {R x} G (y x) ∧ AreaNear ε (R x) G (y x) ∧ AreaBack ε (R x) G (y x)} μ := by
  have hm := measurable_nearOffTest F (Prod.snd : X × FrameCode F → FrameCode F) measurable_snd
    (y ∘ Prod.fst) (hy.comp measurable_fst) (R ∘ Prod.fst)
    (K ∘ Prod.fst) (hK.comp measurable_fst) (fun p => hR p.1) hε
  have hp := MoT.Pf.S18_N7m.nullMeasurableSet_proj μ hm
  apply hp.congr
  filter_upwards [hreg] with x hx
  apply propext
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨p.frame F, rfl, (nearOffTest_iff ε (R x) (p.frame F) hx).mp hp⟩
  · rintro ⟨G, hc, hG⟩
    obtain ⟨p, rfl⟩ := frameCode_surjective F G hc
    exact ⟨p, (nearOffTest_iff ε (R x) (p.frame F) hx).mpr hG⟩

theorem nullMeasurable_nearOff (μ : Measure X) [SFinite μ]
    (y : X → LoopDisk) (hy : Measurable y) (R : X → Set ℂ)
    (K : X → Closeds Sphere) (hK : Measurable K)
    (hR : ∀ x, (K x : Set Sphere) = OnePoint.some '' R x)
    (hreg : ∀ᵐ x ∂μ, RegularDisk (y x)) {ε : ℝ} (hε : 0 ≤ ε) :
    NullMeasurableSet {x | NearOff ε (R x) D (y x)} μ := by
  have hc (c : CapCode D) : NullMeasurableSet {x | ∃ F : Frame D, F.cap = c.cap ∧
      SpatialNear ε {R x} F (y x) ∧ AreaNear ε (R x) F (y x) ∧ AreaBack ε (R x) F (y x)} μ := by
    by_cases h : ∃ F : Frame D, F.cap = c.cap
    · obtain ⟨F, hF⟩ := h
      simpa only [hF] using nullMeasurable_fixed_cap μ F y hy R K hK hR hreg hε
    · have he : {x | ∃ F : Frame D, F.cap = c.cap ∧
          SpatialNear ε {R x} F (y x) ∧ AreaNear ε (R x) F (y x) ∧ AreaBack ε (R x) F (y x)} = ∅ := by
        ext x
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
        exact fun ⟨F, hF, _⟩ => h ⟨F, hF⟩
      rw [he]
      exact MeasurableSet.empty.nullMeasurableSet
  convert NullMeasurableSet.iUnion hc using 1
  ext x
  simp only [mem_ofPred_eq, mem_iUnion, nearOff_iff_caps]

theorem NearOffMeasurable_of : CriticalFK.S48.NearOffMeasurable := by
  intro Ω mΩ T hT j ε hε D
  haveI : IsProbabilityMeasure T.law := hT.1
  exact nullMeasurable_nearOff T.law T.disk hT.2.1
    (fun ω => T.map ω j '' Metric.closedBall 0 1) (treeHole T j)
    (measurable_treeHole T hT j) (treeHole_coe T j)
    (hT.2.2.2.2.2.2.2.mono fun _ h => h.1) hε.le

#print axioms NearOffMeasurable_of
end CriticalFK.P493
