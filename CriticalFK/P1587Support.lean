import CriticalFK.P1587Measurable
import CriticalFK.P1432Plan

/-! P1587: `P1432.Gap2` from charts at almost every sample. One chart which works on a set of marks of positive
outer mass is enough, since the event and the signature are Borel in the embedded input. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1587
open I01

variable {Ω : Type} [MeasurableSpace Ω]

/-- The marks for which block q works for K inside U and shows exactly the disk of the caller a. -/
def ShowsDisk (x : RawSurfaceData Ω) (L : BlockLimits Ω) (K : Set ℂ) (U : Window) (ω : Ω) (a : S12.Address)
    (q : LocalChartType) (m : MosaicMarks) : Prop :=
  P598.Good .marks x K (U : Set ℂ) q (ω,m) ∧
    entryData q.1 q.2 (L.cut q.1 (ω,m)) = diskEntry (surfaceInput x ω) a ∧
    blockPlaces .marks x q.1 q.2 (ω,m) = diskPlaces (surfaceInput x ω) a

/-- At almost every sample every disk around K in U is shown by a chart. -/
def DisksShown (x : RawSurfaceData Ω) (L : BlockLimits Ω) (K : Set ℂ) (U : Window) : Prop :=
  ∀ᵐ ω ∂x.primary.law, ∀ a, P1432.DiskAround K U (surfaceInput x ω) a →
    ∃ q, IsDisk (P598.blueAt (surfaceInput x ω) a) q ∧ mosaicMarkLaw {m | ShowsDisk x L K U ω a q m} ≠ 0

theorem dirac_ac {A : Type*} [MeasurableSpace A] {μ : Measure A} {s : A} (h : μ {s} ≠ 0) :
    Measure.dirac s ≪ μ := by
  refine Measure.AbsolutelyContinuous.mk fun B hB h0 => ?_
  rw [Measure.dirac_apply' _ hB, indicator_of_notMem]
  exact fun hs => h (measure_mono_null (singleton_subset_iff.2 hs) h0)

theorem dirac_ne {A : Type*} [MeasurableSpace A] (s : A) : Measure.dirac s ≠ 0 := by
  intro h
  have := congrArg (fun μ : Measure A => μ univ) h
  simp at this

theorem signature_apply {G : Set P598.Marked} {f : P598.Marked → P598.BlockData} (hG : MeasurableSet G)
    (hf : Measurable f) (v : SurfaceInput) (σ : LocalSignature) :
    P1432.signatureKernel G f v {σ} =
      P598.chartWeight {e | (v,e) ∈ G ∧ P1432.signatureOf (f (v,e),e) = σ} := by
  rw [P1432.signatureKernel, Kernel.map_apply' _ P1432.signatureOf_measurable _ (measurableSet_singleton σ),
    P598.chartKernel_apply hG hf v (P1432.signatureOf_measurable (measurableSet_singleton σ))]
  rfl

theorem weight_pos {T : Set (LocalChartType × MosaicMarks)} (hT : MeasurableSet T) (q : LocalChartType)
    (h : mosaicMarkLaw {m | (q,m) ∈ T} ≠ 0) : P598.chartWeight T ≠ 0 := by
  have := P599.marks_sfinite
  intro h0
  have h1 : ((Measure.count : Measure LocalChartType).prod mosaicMarkLaw) T = 0 :=
    absolutelyContinuous_toFinite _ h0
  rw [Measure.prod_apply hT, lintegral_count] at h1
  exact h (ENNReal.tsum_eq_zero.1 h1 q)

/-- One sample. -/
theorem kernel_pos {x : RawSurfaceData Ω} {L : BlockLimits Ω} {K : Set ℂ} {U : Window} {G : Set P598.Marked}
    {f : P598.Marked → P598.BlockData} (hG : MeasurableSet G) (hf : Measurable f) {ω : Ω}
    (hr : ∀ q, ∀ᵐ m ∂mosaicMarkLaw,
      (P598.Good .marks x K (U : Set ℂ) q (ω,m) ↔ (surfaceInput x ω,(q,m)) ∈ G) ∧
      (P598.Good .marks x K (U : Set ℂ) q (ω,m) →
        f (surfaceInput x ω,(q,m)) = P598.blockData .marks x L q (ω,m)))
    {a : S12.Address} {q : LocalChartType} (hq : IsDisk (P598.blueAt (surfaceInput x ω) a) q)
    (h : mosaicMarkLaw {m | ShowsDisk x L K U ω a q m} ≠ 0) :
    P1432.signatureKernel G f (surfaceInput x ω) {diskSignature (surfaceInput x ω) a} ≠ 0 := by
  rw [signature_apply hG hf]
  have hm : Measurable fun e : LocalChartType × MosaicMarks => ((surfaceInput x ω,e) : P598.Marked) :=
    measurable_prodMk_left
  refine weight_pos ((hm hG).inter ((P1432.signatureOf_measurable.comp
    ((hf.comp hm).prodMk measurable_id)) (measurableSet_singleton _))) q fun h0 => h ?_
  refine measure_mono_null_ae ?_ h0
  filter_upwards [hr q] with m hm hs
  obtain ⟨h1,h2,h3⟩ := hs
  refine ⟨hm.1.1 h1,?_⟩
  rw [hm.2 h1]
  exact Prod.ext (number_disk hq) (Prod.ext h2 h3)

theorem Gap2_of_shown (H : ∀ (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω) (T : CostUnits)
    (F : LocalReaders) (L : BlockLimits Ω), IsSurfaceBlocks .free x T F L →
    ∀ (K : Set ℂ) (U : Window), IsCompact K → DisksShown x L K U) : P1432.Gap2 := by
  intro Ω _ x T F L hb K U hK G f hr
  have := P599.marks_sfinite
  obtain ⟨hG,hf,hr⟩ := hr
  have hφ := (P589.SurfaceInputMeasurable_of .free Ω x hb.1).2
  let bad (a : S12.Address) : Set SurfaceInput := {v | P1432.DiskAround K U v a} ∩
    {v | P1432.signatureKernel G f v {diskSignature v a} = 0}
  have hbad (a : S12.Address) : MeasurableSet (bad a) := by
    refine (disk_measurable hK U a).inter ?_
    have hs : MeasurableSet {z : SurfaceInput × LocalSignature | z.2 = diskSignature z.1 a} :=
      measurableSet_eq_fun measurable_snd ((signature_measurable a).comp measurable_fst)
    have h := Kernel.measurable_kernel_prodMk_left (κ := P1432.signatureKernel G f) hs
    exact h (measurableSet_singleton 0)
  refine ⟨(⋃ a, bad a)ᶜ,?_,?_⟩
  · refine (ae_map_iff hφ (MeasurableSet.iUnion hbad).compl).2 ?_
    filter_upwards [H Ω x T F L hb K U hK, ae_all_iff.2 fun q => Measure.ae_ae_of_ae_prod (hr q)]
      with ω h1 h2 hv
    obtain ⟨a,ha,h0⟩ := mem_iUnion.1 hv
    obtain ⟨q,hq,hq'⟩ := h1 a ha
    exact kernel_pos hG hf h2 hq hq' h0
  · rintro v hv w hw ⟨a,b,ha,hb',hs,hq⟩
    have hv' : P1432.signatureKernel G f v {diskSignature v a} ≠ 0 := fun h0 =>
      hv (mem_iUnion.2 ⟨a,ha,h0⟩)
    have hw' : P1432.signatureKernel G f w {diskSignature v a} ≠ 0 := fun h0 =>
      hw (mem_iUnion.2 ⟨b,hb',by rw [signature_shared ha hb' hs hq] at h0; exact h0⟩)
    exact ⟨Measure.dirac (diskSignature v a),dirac_ne _,
      dirac_ac hv',dirac_ac hw'⟩

end CriticalFK.P1587
#print axioms CriticalFK.P1587.Gap2_of_shown
