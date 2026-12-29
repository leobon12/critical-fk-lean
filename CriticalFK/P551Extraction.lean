import CriticalFK.P551Compactness

noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P551
open I01

/-- The finite reference coordinates before continuation trees are added. -/
abbrev ReferenceBase := BlockParameter × (ℕ → BlockReadout)
def referenceBase (z : BlockParameter × BlockPayload) : ReferenceBase := (z.1,z.2.1)

/-- Scales, modes and finite block coordinates before continuation trees are added. -/
abbrev ActualBase (c : FiniteChartCode) :=
  (Fin c.blocks → ReferenceBase) × ChartScales × (Option (Fin c.blocks) → ℕ → EntryMode)
def actualBase (c : FiniteChartCode) (z : BlockJoint c) : ActualBase c :=
  (fun b => referenceBase (z.2.1 b),z.2.2.1,z.2.2.2.1)

def ReferenceBaseTight : Prop :=
  ∀ (P : ℕ → ℝ), (∀ j, 0 < P j) → Tendsto P atTop atTop →
    ∀ (F : LocalReaders), F.Borel → ∀ c b,
      IsTightMeasureSet (range fun j => (referencePairLaw c b (P j) (F j c b)).map referenceBase)

def ActualBaseTight : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω) (F : LocalReaders),
    F.Borel → IsMarkedPrimaryExtraction p → ∀ c bound,
      IsTightMeasureSet (range fun j =>
        (finiteChartJoint p F c bound j).map (actualBase c))

def ActualTight : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω) (F : LocalReaders),
    F.Borel → IsMarkedPrimaryExtraction p → ∀ c bound,
      IsTightMeasureSet (range (finiteChartJoint p F c bound))

/-- Keep the original whole experiment, extract its sizes, and add a fresh uniform tape. -/
def liftRaw {Ω : Type} [MeasurableSpace Ω] (x : RawSurfaceData Ω) (r : ℕ → ℕ) :
    RawSurfaceData (Ω × Seeds) where
  primary := {
    law := x.primary.law.prod seedsLaw
    scale := x.primary.scale ∘ r
    finite j z := x.primary.finite (r j) z.1
    limit z := x.primary.limit z.1
    placement z j := x.primary.placement z.1 (r j) }
  sphere z := x.sphere z.1
  height z := x.height z.1

def StableRealization : Prop :=
  I01.ChartCodeStabilizes → I01.ChartCutBorel → I01.BlockReadoutBorel →
    I01.ChartMarkingFinite → ActualTight →
    ∀ (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω) (F : LocalReaders),
      F.Borel → IsRawChartExtraction x →
      ∃ (r : ℕ → ℕ) (L : BlockLimits (Ω × Seeds)), StrictMono r ∧
        ActualBlockLimits (liftRaw x r).primary (F ∘ r) L

def RawTransport : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω),
    IsRawChartExtraction x → ∀ r : ℕ → ℕ, StrictMono r →
      IsRawChartExtraction (x.restrict r) ∧
      IsRawChartExtraction (liftRaw x r) ∧ SameRawStages x (liftRaw x r) r

theorem weakLimit_subseq {E : Type} [MeasurableSpace E] [TopologicalSpace E]
    {ν : ℕ → Measure E} {μ : Measure E} (h : S03.WeakLimit ν μ)
    {r : ℕ → ℕ} (hr : StrictMono r) : S03.WeakLimit (ν ∘ r) μ :=
  ⟨fun j => h.1 (r j),h.2.1,fun f => (h.2.2 f).comp hr.tendsto_atTop⟩

theorem sameRawStages_comp {Ω Ω' Ω'' : Type}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace Ω'']
    {x : RawSurfaceData Ω} {y : RawSurfaceData Ω'} {z : RawSurfaceData Ω''}
    {r s : ℕ → ℕ} (hxy : SameRawStages x y r) (hyz : SameRawStages y z s) :
    SameRawStages x z (r ∘ s) := by
  refine ⟨hyz.1.trans (congrArg (fun f => f ∘ s) hxy.1),fun j => ?_⟩
  exact ⟨(hxy.2 (s j)).1,(hyz.2 j).2.1,(hyz.2 j).2.2.trans (hxy.2 (s j)).2.2⟩

theorem sameRawStages_restrict {Ω : Type} [MeasurableSpace Ω]
    (x : RawSurfaceData Ω) (hx : IsRawChartExtraction x) (r : ℕ → ℕ) :
    SameRawStages x (x.restrict r) r := by
  have hm : ∀ j, Measurable (rawStage x j) := fun j =>
    ((hx.1.1.1.2.1 j).2.1).prodMk
      (((hx.2.1 j).1.prodMk (hx.2.1 j).2).prodMk
        (hx.1.2.1.prodMk hx.1.2.2.1))
  exact ⟨rfl,fun j => ⟨hm (r j),hm (r j),rfl⟩⟩

theorem blockExtraction_of_components
    (hprob : I01.BlockReferenceProbability) (href : ReferenceTight)
    (hcode : I01.ChartCodeStabilizes) (hcut : I01.ChartCutBorel)
    (hread : I01.BlockReadoutBorel) (hmark : I01.ChartMarkingFinite)
    (ht : ActualTight) (hs : StableRealization) (hraw : RawTransport) :
    I01.BlockExtractionExists := by
  intro Ω m x F hF hx
  obtain ⟨r₀,μ,hr₀,hμ⟩ := reference_diagonal hprob href x.primary.scale
    (fun j => (hx.1.1.1.2.1 j).1) hx.1.1.1.1 F hF
  let x₀ := x.restrict r₀
  have hx₀ : IsRawChartExtraction x₀ := (hraw Ω x hx r₀ hr₀).1
  have hF₀ : LocalReaders.Borel (F ∘ r₀) := fun j => hF (r₀ j)
  obtain ⟨r₁,L,hr₁,hL⟩ := hs hcode hcut hread hmark ht Ω x₀ (F ∘ r₀) hF₀ hx₀
  let y := liftRaw x₀ r₁
  have hy : IsRawChartExtraction y := (hraw Ω x₀ hx₀ r₁ hr₁).2.1
  let L' : BlockLimits (Ω × Seeds) := { L with reference := μ }
  refine ⟨r₀ ∘ r₁,hr₀.comp hr₁,Ω × Seeds,inferInstance,y,L',hy,?_,?_⟩
  · exact sameRawStages_comp (sameRawStages_restrict x hx r₀)
      (hraw Ω x₀ hx₀ r₁ hr₁).2.2
  · refine ⟨hy.1.1,⟨(fun j => hF (r₀ (r₁ j))),hy.2.1⟩,?_,hL⟩
    intro c b
    exact ⟨(hμ c b).1,weakLimit_subseq (hμ c b).2 hr₁⟩

end CriticalFK.P551
