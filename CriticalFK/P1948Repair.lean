import CriticalFK.P1768Read
import CriticalFK.K13Users

/-! P1948: the repaired text of `P1768.DiskReadout`, and the proof that its only user, `P1768.turnFree_of`, needs no more. Two hypotheses are
added, both at hand where the readout is used: the caller a is a disk around K (`P1432.DiskAround`: fresh, positive, positive perimeter, K in its
interior), and the block has the colour of its disk (`P1587.IsDisk`). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1948
open I01 P701 P1432 P1586 P1768

/-- **`P1768.DiskReadout`, repaired**: with `DiskAround` and the colour of the block. -/
def Readout : Prop :=
  ∃ Ψ : DiskReading, (∀ u, Measurable (Ψ u)) ∧ Rootless Ψ ∧ ∀ K : Set ℂ, IsCompact K →
    ∃ R : (Bool × Content) × (ℕ → ℝ≥0∞) → SurfaceProfiles, Measurable R ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω) (T : CostUnits) (L : BlockLimits Ω),
        IsSurfaceBlocks .free x T (stageReaders (readerOf Ψ) T) L → ∀ c : FiniteChartCode, c.Separable → ∀ b, OneDisk c b →
          ∀ (a : S12.Address) (U : Window), ∀ᵐ z ∂allChartMeasure x.primary c,
            DiskAround K U (surfaceInput x z.1) a → P1587.IsDisk (colourAt (surfaceInput x z.1) a) ⟨c,b⟩ → BlockProtects .marks x c b K z →
            entryData c b (L.cut c z) = P1587.diskEntry (surfaceInput x z.1) a →
            blockPlaces .marks x c b z = P1587.diskPlaces (surfaceInput x z.1) a →
            R ((colourAt (surfaceInput x z.1) a,turned (content (surfaceInput x z.1) a)),costsOf (L.actual c b z).2) =
              restrictProfiles K (surfaceProfiles .marks x T z.1)

/-- The old text implies the new one. -/
theorem readout_of_old (h : DiskReadout) : Readout := by
  obtain ⟨Ψ,h1,h2,h3⟩ := h
  refine ⟨Ψ,h1,h2,fun K hK => ?_⟩
  obtain ⟨R,h4,h5⟩ := h3 K hK
  refine ⟨R,h4,fun Ω _ x T L hx c hc b hb a U => ?_⟩
  by_cases ha : a ≠ [] ∧ a ≠ [0]
  · filter_upwards [h5 Ω x T L hx c hc b hb a ha.1 ha.2] with z hz _ _ using hz
  · exact .of_forall fun z hz => absurd ⟨hz.1,hz.2.1⟩ ha

/-- `P1768.colourAt` is the copy of `P598.blueAt`. -/
theorem walk_eq (v : SurfaceInput) : ∀ (l s : S12.Address) (b : Bool), walkBlue v s b l = P598.walkBlue v s b l
  | [], _, _ => rfl
  | _ :: l, _, _ => walk_eq v l _ _

theorem colour_eq (v : SurfaceInput) (a : S12.Address) : P598.blueAt v a = colourAt v a := by
  match a with
  | [] => rfl
  | 0 :: l => exact (walk_eq v l _ _).symm
  | (i+1) :: l => exact (walk_eq v ((i+1) :: l) _ _).symm

variable {Ω : Type} [MeasurableSpace Ω]

/-- One chart, one bound, one address. -/
theorem chart_seen (hC : ChartsFromInput) {x : RawSurfaceData Ω} [IsFiniteMeasure x.primary.law] {T : CostUnits} {Ψ : DiskReading}
    {L : BlockLimits Ω} (hx : IsSurfaceBlocks .free x T (stageReaders (readerOf Ψ) T) L) {K : Set ℂ} (hK : IsCompact K) (U : Window)
    {R : (Bool × Content) × (ℕ → ℝ≥0∞) → SurfaceProfiles} (hR : Measurable R) (M : Kernel Content (ℕ → ℝ≥0∞)) [IsMarkovKernel M]
    {c : FiniteChartCode} (hc : c.Separable) {b : Fin c.blocks} {a : S12.Address} (bound : ℕ)
    (hread : ∀ᵐ z ∂allChartMeasure x.primary c,
      DiskAround K U (surfaceInput x z.1) a → P1587.IsDisk (colourAt (surfaceInput x z.1) a) ⟨c,b⟩ → BlockProtects .marks x c b K z →
      entryData c b (L.cut c z) = P1587.diskEntry (surfaceInput x z.1) a →
      blockPlaces .marks x c b z = P1587.diskPlaces (surfaceInput x z.1) a →
      R ((colourAt (surfaceInput x z.1) a,turned (content (surfaceInput x z.1) a)),costsOf (L.actual c b z).2) =
        restrictProfiles K (surfaceProfiles .marks x T z.1))
    (hlaw : ∀ S : Set (SurfaceInput × MosaicMarks), MeasurableSet S →
      (∀ m ∈ S, ∃ p, P598.nodeAt m.1 a = some p ∧ p.2.1 = true ∧ 0 < P598.perimOf p ∧ P598.sourceOf p ≠ 0) →
      (∀ᵐ z ∂limitChartMeasure x.primary c bound, markedInput x z ∈ S →
        entryData c b (L.cut c z) = P1587.diskEntry (surfaceInput x z.1) a) →
      ((limitChartMeasure x.primary c bound).restrict (markedInput x ⁻¹' S)).map
          (fun z => (markedInput x z,costsOf (L.actual c b z).2)) =
        (((limitChartMeasure x.primary c bound).restrict (markedInput x ⁻¹' S)).map (markedInput x)) ⊗ₘ
          M.comap (fun m => turned (content m.1 a)) (seen_measurable a)) :
    ∀ᵐ z ∂limitChartMeasure x.primary c bound,
      P1587.IsDisk (colourAt (surfaceInput x z.1) a) ⟨c,b⟩ → BlockProtects .marks x c b K z → DiskAround K U (surfaceInput x z.1) a →
      entryData c b (L.cut c z) = P1587.diskEntry (surfaceInput x z.1) a →
      blockPlaces .marks x c b z = P1587.diskPlaces (surfaceInput x z.1) a →
      P599.profileKernel x .marks T K (surfaceInput x z.1) =
        seenKernel M R (colourAt (surfaceInput x z.1) a,turned (content (surfaceInput x z.1) a)) := by
  have := P599.marks_sfinite
  have hX := (P589.SurfaceInputMeasurable_of .free Ω x hx.1).2
  have hV : Measurable (surfaceProfiles .marks x T) := (hx.2.2.1 .marks).2.1
  have hj : Measurable (restrictProfiles K) := by unfold restrictProfiles; fun_prop
  obtain ⟨⟨S₀,hS₀,hSe⟩,⟨C,hCm,hCe⟩,hW⟩ := hC .free Ω x T _ L hx c hc
  obtain ⟨⟨W,hWm,hWe⟩,hP⟩ := hW .marks (by decide) b
  obtain ⟨S',hS',hSe'⟩ := hP K hK
  let μ := limitChartMeasure x.primary c bound
  have hle : μ ≤ allChartMeasure x.primary c := Measure.restrict_mono_set _ (subset_iUnion _ bound)
  have hac := (Measure.absolutelyContinuous_of_le hle).ae_le
  -- the inputs and marks where the block is seen to be the disk a
  let S₁ : Set (SurfaceInput × MosaicMarks) := {m | entryData c b (C m) = P1587.diskEntry m.1 a} ∩
    ({m | W m = P1587.diskPlaces m.1 a} ∩ ({m | DiskAround K U m.1 a} ∩ {m | P1587.IsDisk (colourAt m.1 a) ⟨c,b⟩}))
  have hS₁ : MeasurableSet S₁ :=
    (measurableSet_eq_fun ((P599.entryData_measurable c b).comp hCm) ((P1587.entry_measurable a).comp measurable_fst)).inter
      ((measurableSet_eq_fun hWm ((P1587.diskPlaces_measurable a).comp measurable_fst)).inter
        ((measurable_fst (P1586.disk_measurable hK U a)).inter
          (((colourAt_measurable a).comp measurable_fst) (MeasurableSet.of_discrete (s := {u : Bool | P1587.IsDisk u ⟨c,b⟩})))))
  have hw : AEMeasurable (markedInput x) (x.primary.law.prod mosaicMarkLaw) :=
    (hX.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).prodMk measurable_snd.aemeasurable
  have hl := hlaw S₁ hS₁ (fun m hm => by
    obtain ⟨-,-,p,hp,h1,h2,h3,-⟩ := hm.2.2.1
    exact ⟨p,hp,h1,h2,h3⟩) (by
    filter_upwards [hac hCe] with z hz hm
    rw [hz]; exact hm.1)
  let E : Set (Ω × MosaicMarks) := markedInput x ⁻¹' S₁ ∩ stableChartEvent x.primary c bound
  have hEr : μ.restrict (markedInput x ⁻¹' S₁) = (x.primary.law.prod mosaicMarkLaw).restrict E :=
    Measure.restrict_restrict₀ ((hw.mono_measure Measure.restrict_le_self).nullMeasurable hS₁)
  have hfin : IsFiniteMeasure μ := (hx.2.2.2.2.2.1.2.2 c bound).2.1
  have hfE : IsFiniteMeasure ((x.primary.law.prod mosaicMarkLaw).restrict E) := by rw [← hEr]; infer_instance
  change (μ.restrict _).map _ = ((μ.restrict _).map _) ⊗ₘ _ at hl
  rw [hEr] at hl
  have hE : ∀ᵐ z ∂x.primary.law.prod mosaicMarkLaw, z ∈ E ↔
      (surfaceInput x z.1,z.2) ∈ S₁ ∩ (S₀ ∩ {m | ∀ i ∈ m.2.2, i ≤ bound}) := by
    filter_upwards [hSe] with z hz
    change (_ ∧ z ∈ stableChartEvent x.primary c bound) ↔ _
    rw [P596.stable_iff, hz]
    rfl
  let h : (SurfaceInput × MosaicMarks) × (ℕ → ℝ≥0∞) → SurfaceProfiles := fun q =>
    R ((colourAt q.1.1 a,turned (content q.1.1 a)),q.2)
  have hh : Measurable h := hR.comp ((((colourAt_measurable a).comp measurable_fst.fst).prodMk
    ((seen_measurable a).comp measurable_fst)).prodMk measurable_snd)
  have hY : Measurable fun z => costsOf (L.actual c b z).2 := costsOf_measurable.comp (hx.2.2.2.2.2.1.1 c b).snd
  have hEle : (x.primary.law.prod mosaicMarkLaw).restrict E ≤ μ := by rw [← hEr]; exact Measure.restrict_le_self
  have hEac := (Measure.absolutelyContinuous_of_le hEle).ae_le
  have hEin : ∀ᵐ z ∂(x.primary.law.prod mosaicMarkLaw).restrict E, markedInput x z ∈ S₁ := by
    rw [← hEr]
    exact ae_restrict_mem₀ ((hw.mono_measure Measure.restrict_le_self).nullMeasurable hS₁)
  have hmain := P596.kernel_of_payload x.primary.law mosaicMarkLaw hX hV.aemeasurable
    (hS₁.inter (hS₀.inter (P596.measurable_bounded bound))) hE
    (M.comap (fun m => turned (content m.1 a)) (seen_measurable a)) hY.aemeasurable hl hh hj hS' (by
      filter_upwards [hEac (hac hread), hEac (hac hSe'), hEac (hac hCe), hEac (hac hWe), hEin] with z h1 h2 h3 h4 h5 h6
      exact h1 h5.2.2.1 h5.2.2.2 (h2.2 h6) (by rw [h3]; exact h5.1) (by rw [h4]; exact h5.2.1))
  have h2 : ∀ᵐ z ∂x.primary.law.prod mosaicMarkLaw, P599.profileKernel x .marks T K (surfaceInput x z.1) =
      (condDistrib (surfaceProfiles .marks x T) (surfaceInput x) x.primary.law (surfaceInput x z.1)).map (restrictProfiles K) := by
    have h := ae_of_ae_map hX (condDistrib_comp hX hV.aemeasurable hj)
    filter_upwards [Measure.quasiMeasurePreserving_fst (μ := x.primary.law) (ν := mosaicMarkLaw) |>.ae h] with z hz
    rw [Kernel.map_apply _ hj] at hz
    exact hz
  rw [← hEr] at hmain
  have hmain := (ae_restrict_iff'₀ ((hw.mono_measure Measure.restrict_le_self).nullMeasurable hS₁)).1 hmain
  filter_upwards [hmain, hac hSe', hac hCe, hac hWe, ae_restrict_of_ae h2] with z h1 h3 h4 h5 h6 k0 k1 k2 k3 k4
  rw [h6, h1 ⟨(congrArg (entryData c b) h4.symm).trans k3,h5.symm.trans k4,k2,k0⟩ (h3.1 k1), seenKernel_apply M hR]
  rfl

/-- **`TurnFree` from the two statements on one disk.** -/
theorem turnFree_of (hR : Readout) (hL : DiskLaw) (hB : SurfaceBlockExtractionExists) (hC : ChartsFromInput)
    (hD : ∀ (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω) (T : CostUnits) (F : LocalReaders) (L : BlockLimits Ω),
      IsSurfaceBlocks .free x T F L → ∀ (K : Set ℂ) (U : Window), IsCompact K → P1587.DisksShown x L K U) : TurnFree := by
  intro Ω _ x _ T hx hT hl K U hK
  obtain ⟨Ψ,hΨ,hΨr,hread⟩ := hR
  obtain ⟨R,hRm,hread⟩ := hread K hK
  obtain ⟨r,Ω',_,y,L,-,-,e,hy⟩ := hB .free Ω x T (stageReaders (readerOf Ψ) T) hx hT hl (fun j c b => readerOf_measurable hΨ _ c b)
  have hy : IsSurfaceBlocks .free y (T.restrict r) (stageReaders (readerOf Ψ) (T.restrict r)) L := hy
  have := (P589.surface_core _ y hy.1).1
  have := P599.marks_sfinite
  obtain ⟨M,hM,hlaw⟩ := hL Ψ hΨ hΨr Ω' y _ L hy
  have hXx := (P589.SurfaceInputMeasurable_of .free Ω x hx).2
  have hXy := (P589.SurfaceInputMeasurable_of .free Ω' y hy.1).2
  have hj : Measurable (restrictProfiles K) := by unfold restrictProfiles; fun_prop
  have hpx : AEMeasurable (fun ω => (surfaceInput x ω,fun g => surfaceProfiles g x T ω)) x.primary.law :=
    hXx.prodMk (measurable_pi_iff.2 fun g => (hl g).2.1).aemeasurable
  have hpy : AEMeasurable (fun ω => (surfaceInput y ω,fun g => surfaceProfiles g y (T.restrict r) ω)) y.primary.law :=
    hXy.prodMk (measurable_pi_iff.2 fun g => (hy.2.2.1 g).2.1).aemeasurable
  have hpr : Measurable fun q : SurfaceInput × (ReadChart → SurfaceProfiles) => (q.1,restrictProfiles K (q.2 .marks)) :=
    measurable_fst.prodMk (hj.comp ((measurable_pi_apply _).comp measurable_snd))
  have ek : P599.profileKernel y .marks (T.restrict r) K = P599.profileKernel x .marks T K := by
    refine profileKernel_congr ?_
    have h := congrArg (Measure.map fun q : SurfaceInput × (ReadChart → SurfaceProfiles) => (q.1,restrictProfiles K (q.2 .marks))) e
    rwa [AEMeasurable.map_map_of_aemeasurable hpr.aemeasurable hpy, AEMeasurable.map_map_of_aemeasurable hpr.aemeasurable hpx] at h
  have ei : y.primary.law.map (surfaceInput y) = x.primary.law.map (surfaceInput x) := by
    have h := congrArg (Measure.map Prod.fst) e
    rwa [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hpy,
      AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hpx] at h
  rw [← ek, ← ei]
  have := seenKernel_markov M hRm
  let q (a : S12.Address) (v : SurfaceInput) : Bool × Content := (colourAt v a,turned (content v a))
  have hq (a : S12.Address) : Measurable (q a) :=
    (colourAt_measurable a).prodMk (turned_measurable.comp (content_measurable a))
  let good (a : S12.Address) : Set SurfaceInput := {v | DiskAround K U v a → P599.profileKernel y .marks (T.restrict r) K v = seenKernel M R (q a v)}
  have hgood (a : S12.Address) : MeasurableSet (good a) := by
    have h1 : MeasurableSet {v : SurfaceInput | P599.profileKernel y .marks (T.restrict r) K v = seenKernel M R (q a v)} :=
      (measurable_id.prodMk (hq a)) (kernel_eq_measurable (P599.profileKernel y .marks (T.restrict r) K) (seenKernel M R))
    have h2 : good a = {v | DiskAround K U v a}ᶜ ∪ {v | P599.profileKernel y .marks (T.restrict r) K v = seenKernel M R (q a v)} := by
      ext v; exact imp_iff_not_or
    rw [h2]
    exact (P1586.disk_measurable hK U a).compl.union h1
  refine ⟨⋂ a, good a,?_,?_⟩
  · refine (ae_map_iff hXy (MeasurableSet.iInter hgood)).2 ?_
    have hall : ∀ᵐ z ∂y.primary.law.prod mosaicMarkLaw, ∀ (t : LocalChartType) (a : S12.Address), P1587.IsDisk (colourAt (surfaceInput y z.1) a) t →
        t.1.Separable → (∃ bound, z ∈ stableChartEvent y.primary t.1 bound) → BlockProtects .marks y t.1 t.2 K z →
        DiskAround K U (surfaceInput y z.1) a → entryData t.1 t.2 (L.cut t.1 z) = P1587.diskEntry (surfaceInput y z.1) a →
        blockPlaces .marks y t.1 t.2 z = P1587.diskPlaces (surfaceInput y z.1) a →
        P599.profileKernel y .marks (T.restrict r) K (surfaceInput y z.1) = seenKernel M R (q a (surfaceInput y z.1)) := by
      refine ae_all_iff.2 fun t => ae_all_iff.2 fun a => ?_
      by_cases ht : OneDisk t.1 t.2 ∧ t.1.Separable ∧ a ≠ [] ∧ a ≠ [0]
      · obtain ⟨ht,hs,ha,ha'⟩ := ht
        have h1 : ∀ᵐ z ∂allChartMeasure y.primary t.1,
            P1587.IsDisk (colourAt (surfaceInput y z.1) a) t → BlockProtects .marks y t.1 t.2 K z → DiskAround K U (surfaceInput y z.1) a →
            entryData t.1 t.2 (L.cut t.1 z) = P1587.diskEntry (surfaceInput y z.1) a →
            blockPlaces .marks y t.1 t.2 z = P1587.diskPlaces (surfaceInput y z.1) a →
            P599.profileKernel y .marks (T.restrict r) K (surfaceInput y z.1) = seenKernel M R (q a (surfaceInput y z.1)) :=
          (ae_allCharts y.primary t.1 _).2 fun bound => chart_seen hC hy hK U hRm M hs bound
            (hread Ω' y _ L hy t.1 hs t.2 ht a U) (hlaw t.1 hs t.2 ht bound a ha ha')
        have hn : NullMeasurableSet (⋃ bound, stableChartEvent y.primary t.1 bound) (y.primary.law.prod mosaicMarkLaw) :=
          NullMeasurableSet.iUnion fun bound => (hy.2.2.2.2.2.1.2.2 t.1 bound).1
        filter_upwards [(ae_restrict_iff'₀ hn).1 h1] with z hz hd _ hb
        exact hz (mem_iUnion.2 hb) hd
      · exact ae_of_all _ fun z h1 h2 _ _ h3 => absurd ⟨h1.2.1,h2,h3.1,h3.2.1⟩ ht
    filter_upwards [hD Ω' y _ _ L hy K U hK, Measure.ae_ae_of_ae_prod hall] with ω h1 h2
    refine mem_iInter.2 fun a ha => ?_
    obtain ⟨t,ht,hpos⟩ := h1 a ha
    by_contra hne
    refine hpos (measure_mono_null (fun m hm => ?_) (ae_iff.1 h2))
    intro hall
    obtain ⟨hg,he,hp⟩ := hm
    exact hne (hall t a (colour_eq _ a ▸ ht) hg.1.1 hg.1.2.1 hg.1.2.2 ha he hp)
  · rintro v hv w hw ⟨a,b,ha,hb,h,hc⟩
    rw [mem_iInter.1 hv a ha, mem_iInter.1 hw b hb]
    exact congrArg (seenKernel M R) (Prod.ext hc h)

end CriticalFK.P1948
#print axioms CriticalFK.P1948.turnFree_of
