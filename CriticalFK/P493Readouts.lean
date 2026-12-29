import CriticalFK.P493FrameCode
import CriticalFK.P493FiniteMeasure
import CriticalFK.P84Area
import CriticalFK.P88Canon
import CriticalFK.P91Unif

/-! Measurable readouts of a frame and of the unresolved compact cell. -/
noncomputable section
open Set MeasureTheory Topology TopologicalSpace
open scoped Classical ENNReal NNReal
namespace CriticalFK.P493
open S48 ST3

local instance : MeasurableSpace (Closeds Sphere) := borel _
local instance : BorelSpace (Closeds Sphere) := ⟨rfl⟩

theorem finite_frame_area {D : S08.Filling} (F : Frame D) : IsFiniteMeasure F.area := by
  letI : IsFiniteMeasure (ST1.area (ST1.representative F.cap.sample.1).1.val) :=
    ⟨(P84.area_le_one _ MeasurableSet.univ).trans_lt ENNReal.one_lt_top⟩
  unfold Frame.area S09.placedArea
  constructor
  apply lt_of_le_of_lt (Measure.restrict_apply_le _ _)
  rw [Measure.smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

def frameArea {D : S08.Filling} (F : Frame D) : FiniteMeasure Sphere :=
  ⟨F.area, finite_frame_area F⟩

theorem measurable_frameArea {D : S08.Filling} (F : Frame D) :
    Measurable fun p : FrameCode F => frameArea (p.frame F) := by
  have hf : ∀ p : FrameCode F,
      IsFiniteMeasure (ST1.area (ST1.representative F.cap.sample.1).1.val) :=
    fun _ => ⟨(P84.area_le_one _ MeasurableSet.univ).trans_lt ENNReal.one_lt_top⟩
  have hm : Measurable fun p : FrameCode F × Cap F.cap => (p.1.frame F).place p.2 :=
    continuous_homeoCode_eval.measurable.comp
      ((measurable_fst.comp (measurable_subtype_coe.comp measurable_fst)).prodMk
        (F.place.measurable.comp measurable_snd))
  have hp := P88.measurable_map_family (κ := fun _ : FrameCode F =>
    ST1.area (ST1.representative F.cap.sample.1).1.val)
    (φ := fun p z => (p.frame F).place z) measurable_const hf hm
  exact (P88.measurable_restr (P88.measurable_smul_measure hp
    (ENNReal.ofReal (2 * ((capSample F.cap).1 : ℕ) * areaUnit D.1)))
      closedDisc_closed.measurableSet).subtype_mk

def limitArea (y : LoopDisk) : FiniteMeasure Sphere :=
  ⟨y.area.map OnePoint.some, by dsimp [LoopDisk.area]; infer_instance⟩

theorem measurable_limitArea : Measurable limitArea := by
  have hm : Measurable fun y : LoopDisk => y.area :=
    measurable_subtype_coe.comp measurable_fst.fst.snd.fst
  exact ((Measure.measurable_map OnePoint.some OnePoint.continuous_coe.measurable).comp hm).subtype_mk

theorem measurable_disk_label (t : ℝ) : Measurable fun y : LoopDisk => y.label t :=
  P91.measurable_label.comp (measurable_fst.fst.snd.snd.prodMk
    (measurable_fst.snd.prodMk measurable_const))

def treeHole {Ω : Type} [MeasurableSpace Ω] (T : TreeSpace Ω) (j : ℕ) (ω : Ω) : Closeds Sphere :=
  compactRange ((⟨OnePoint.some, OnePoint.continuous_coe⟩ : C(ℂ, Sphere)).comp (T.shut ω j))

theorem measurable_treeHole {Ω : Type} [MeasurableSpace Ω] (T : TreeSpace Ω)
    (hT : IsDiskTree T) (j : ℕ) : Measurable (treeHole T j) := by
  apply continuous_compactRange.measurable.comp
  apply ContinuousMap.measurable_iff_eval.mpr
  intro z
  exact OnePoint.continuous_coe.measurable.comp (hT.2.2.2.2.1 j z)

theorem treeHole_coe {Ω : Type} [MeasurableSpace Ω] (T : TreeSpace Ω) (j : ℕ) (ω : Ω) :
    (treeHole T j ω : Set Sphere) = OnePoint.some '' (T.map ω j '' Metric.closedBall 0 1) := by
  ext z
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨T.shut ω j w, ⟨w, w.property, by simp [TreeSpace.map, StepData.map, TreeSpace.step, S48.ext]⟩, rfl⟩
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    refine ⟨⟨w, hw⟩, ?_⟩
    simp [TreeSpace.map, StepData.map, TreeSpace.step, S48.ext, hw]

#print axioms measurable_frameArea
#print axioms measurable_treeHole
end CriticalFK.P493
