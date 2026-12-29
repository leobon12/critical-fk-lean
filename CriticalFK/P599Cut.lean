import CriticalFK.P591Identify
import CriticalFK.P591Topology
import CriticalFK.P589Surface
import CriticalFK.I01StatementsCoupling

/-! The limit cut of a surface is the limit of the finite cuts. This is `P591Cut` (P591), word for word
for the reader `I01.finiteChartCut` of the statement file: the module of P591 imports `P591Direction`, which does
not compile since the text of `I01.terminalEntry` was corrected. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal BoundedContinuousFunction
namespace CriticalFK.P599.Cut
open I01 P591

/-- `identify` for a coordinate of a joint limit; the events are read by r. -/
theorem identify_joint {α X J R : Type*} [MeasurableSpace α] [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] [TopologicalSpace.PseudoMetrizableSpace X]
    [StandardBorelSpace X] [TopologicalSpace J] [MeasurableSpace J] [MeasurableSpace R]
    {μ : Measure α} {E : ℕ → Set α} {S : Set α} (hSE : ∀ z ∈ S, ∀ᶠ j in atTop, z ∈ E j)
    (hS : NullMeasurableSet S μ) (hSf : IsFiniteMeasure (μ.restrict S))
    (hEf : ∀ j, IsFiniteMeasure (μ.restrict (E j))) {G : ℕ → α → J} {F : α → J} {r : α → R}
    (π : C(J,X)) (hπ : Measurable π) (C : R → X) (hC : Measurable C) (hG : ∀ j, Measurable (G j))
    (hF : Measurable F) (hr : AEMeasurable (fun z => C (r z)) μ)
    (hlim : ∀ᵐ z ∂μ.restrict S, Tendsto (fun j => π (G j z)) atTop (𝓝 (C (r z))))
    (hw : ∀ A : Set R, MeasurableSet A →
      S03.WeakLimit (fun j => ((μ.restrict (E j)).restrict (r ⁻¹' A)).map (G j))
        (((μ.restrict S).restrict (r ⁻¹' A)).map F)) :
    ∀ᵐ z ∂μ.restrict S, π (F z) = C (r z) := by
  refine identify hSE hS (isFiniteMeasure_restrict.1 hSf)
    (fun j => isFiniteMeasure_restrict.1 (hEf j)) (g := fun j z => π (G j z))
    (fun j => (hπ.comp (hG j)).aemeasurable) (hπ.comp hF).aemeasurable hr hlim fun V hV φ => ?_
  have hψ : Measurable (φ.compContinuous π) := φ.continuous.measurable.comp hπ
  have h := (hw (C ⁻¹' V) (hC hV)).2.2 (φ.compContinuous π)
  rw [integral_map hF.aemeasurable hψ.aestronglyMeasurable] at h
  exact h.congr fun j => integral_map (hG j).aemeasurable hψ.aestronglyMeasurable

variable {Ω : Type} [MeasurableSpace Ω]

theorem surface_finite_measurable (κ : SurfaceKind) (x : RawSurfaceData Ω) (hx : IsSurface κ x) :
    (∀ j, Measurable (x.primary.finite j)) ∧
      ∀ j, Measurable fun ω => finitePrimary (x.primary.finite j ω) (x.primary.scale j)
        (pairAreaUnit (x.primary.scale j)) := by
  cases κ with
  | free => exact ⟨fun j => (hx.1.1.1.2.1 j).2.1, hx.1.1.1.2.2.2.2.2.1.1.1⟩
  | unit n => exact ⟨fun j => (hx.1.2.2.1 j).1, hx.1.2.2.2.2.2.2.1.1.1⟩

instance markLaw_sfinite : SFinite mosaicMarkLaw := by
  have : IsProbabilityMeasure seedLaw := ⟨by simp [seedLaw]⟩
  have : IsProbabilityMeasure seedsLaw := by unfold seedsLaw; infer_instance
  unfold mosaicMarkLaw
  infer_instance

theorem markedInput_aemeasurable (κ : SurfaceKind) (x : RawSurfaceData Ω) (hx : IsSurface κ x) :
    AEMeasurable (markedInput x) (x.primary.law.prod mosaicMarkLaw) := by
  obtain ⟨hp,hm⟩ := P589.SurfaceInputMeasurable_of κ Ω x hx
  exact (hm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).prodMk
    measurable_snd.aemeasurable

theorem comp2 {α A M B : Type*} [MeasurableSpace α] [MeasurableSpace A] [MeasurableSpace M]
    [MeasurableSpace B] (g : A → M → B) (hg : Measurable fun z : A × M => g z.1 z.2)
    {f : α → A} {m : α → M} (hf : Measurable f) (hm : Measurable m) :
    Measurable fun z => g (f z) (m z) := hg.comp (hf.prodMk hm)

theorem cut_comp {α : Type} [MeasurableSpace α] (h1 : I01.ChartCutBorel) (c : FiniteChartCode)
    (P : ℝ) {f : α → PalmSample} {m : α → MosaicMarks} (hf : Measurable f) (hm : Measurable m) :
    Measurable fun z => finiteChartCut c (f z) P (m z) := by
  have h := h1 c P
  exact comp2 (fun a b => finiteChartCut c a P b) h hf hm

theorem pair_comp {α : Type} [MeasurableSpace α] (h2 : I01.BlockReadoutBorel) (c : FiniteChartCode)
    (b : Fin c.blocks) (P : ℝ) (r : LocalReading c b) (hr : Measurable r) {f : α → PalmSample}
    {m : α → MosaicMarks} (hf : Measurable f) (hm : Measurable m) :
    Measurable fun z => actualBlockPair c b (f z) P (m z) r := by
  have h := h2.2 c b P r hr
  generalize actualBlockPair c b = G at h ⊢
  exact comp2 (fun a d => G a P d r) h hf hm

theorem joint_mk {α : Type} [MeasurableSpace α] (c : FiniteChartCode) {a : α → S12.PrimaryInput}
    {b : α → (b : Fin c.blocks) → BlockParameter × BlockPayload} {d : α → ChartCut c}
    (ha : Measurable a) (hb : ∀ i, Measurable fun z => b z i) (hd : Measurable d) :
    Measurable fun z => ((a z,b z,d z) : BlockJoint c) :=
  ha.prodMk ((measurable_pi_iff.2 hb).prodMk hd)

theorem finiteJoint_measurable (h1 : I01.ChartCutBorel) (h2 : I01.BlockReadoutBorel)
    (κ : SurfaceKind) (x : RawSurfaceData Ω) (hx : IsSurface κ x) (F : LocalReaders) (hF : F.Borel)
    (c : FiniteChartCode) (j : ℕ) : Measurable (finiteJointAt x.primary F c j) := by
  obtain ⟨hf,ht⟩ := surface_finite_measurable κ x hx
  have e1 : Measurable fun z : Ω × MosaicMarks => x.primary.finite j z.1 :=
    (hf j).comp measurable_fst
  have e2 : Measurable fun z : Ω × MosaicMarks => z.2 := measurable_snd
  exact joint_mk c ((ht j).comp measurable_fst)
    (fun b => pair_comp h2 c b (x.primary.scale j) (F j c b) (hF j c b) e1 e2)
    (cut_comp h1 c (x.primary.scale j) e1 e2)

theorem limitJoint_measurable (κ : SurfaceKind) (x : RawSurfaceData Ω) (hx : IsSurface κ x)
    (L : BlockLimits Ω) (hA : ∀ c b, Measurable (L.actual c b)) (hC : ∀ c, Measurable (L.cut c))
    (c : FiniteChartCode) : Measurable (limitJointAt x.primary L c) := by
  have h0 : Measurable fun ω => (x.primary.limit ω).tree := (P589.surface_core κ x hx).2.1.fst
  refine (h0.comp measurable_fst).prodMk (Measurable.prodMk ?_ (hC c))
  exact Measurable.of_eval fun b => hA c b

/-- The cut as a continuous coordinate of the joint readings. -/
def cutCoordinate (c : FiniteChartCode) : C(BlockJoint c,ChartCut c) :=
  ⟨fun q => q.2.2,continuous_snd.snd⟩

theorem cutCoordinate_measurable (c : FiniteChartCode) : Measurable (cutCoordinate c) :=
  measurable_snd.snd

/-- If the finite cuts converge to C(X, marks), the limit cut is C(X, marks). -/
theorem cut_eq (h1 : I01.ChartCutBorel) (h2 : I01.BlockReadoutBorel) {κ : SurfaceKind}
    {x : RawSurfaceData Ω} {T : CostUnits} {F : LocalReaders} {L : BlockLimits Ω}
    (hb : IsSurfaceBlocks κ x T F L) (c : FiniteChartCode)
    (C : SurfaceInput × MosaicMarks → ChartCut c) (hC : Measurable C)
    (hlim : ∀ᵐ z ∂allChartMeasure x.primary c,
      Tendsto (fun j => finiteChartCut c (x.primary.finite j z.1) (x.primary.scale j) z.2) atTop
        (𝓝 (C (markedInput x z)))) :
    ∀ᵐ z ∂allChartMeasure x.primary c, L.cut c z = C (markedInput x z) := by
  have hx := hb.1
  have hF := hb.2.2.2.1
  have hA := hb.2.2.2.2.2.1
  have hS := hb.2.2.2.2.2.2
  have i1 := (cut_nice c).borel
  have i2 := (cut_nice c).metric
  have i3 := cut_standard c
  refine (ae_allCharts x.primary c _).2 fun bound => ?_
  have hl := (ae_allCharts x.primary c _).1 hlim bound
  have hB := hA.2.2 c bound
  exact identify_joint (J := BlockJoint c) (R := MarkedReading)
    (μ := x.primary.law.prod mosaicMarkLaw)
    (E := finiteChartEvent x.primary c bound) (S := stableChartEvent x.primary c bound)
    (G := finiteJointAt x.primary F c) (F := limitJointAt x.primary L c) (r := markedReading x T)
    (fun z hz => hz) hB.1 hB.2.1 hB.2.2.1 (cutCoordinate c) (cutCoordinate_measurable c)
    (fun r => C r.1) (hC.comp measurable_fst) (finiteJoint_measurable h1 h2 κ x hx F hF c)
    (limitJoint_measurable κ x hx L hA.1 hA.2.1 c)
    (hC.comp_aemeasurable (markedInput_aemeasurable κ x hx)) hl (hS c bound)

end CriticalFK.P599.Cut
#print axioms CriticalFK.P599.Cut.cut_eq
