import CriticalFK.P701Gaps
import CriticalFK.P701Transfer

/-! P701: from charts with the same signature to equal conditional laws. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P701
open I01

section One
variable {Ω : Type} [MeasurableSpace Ω]

instance marks_sf : SFinite mosaicMarkLaw := by
  have : IsProbabilityMeasure seedLaw := ⟨by simp [seedLaw]⟩
  have : IsProbabilityMeasure seedsLaw := by unfold seedsLaw; infer_instance
  unfold mosaicMarkLaw; infer_instance

/-- The kernels of `profileExperiment` are the coordinates of one conditional law. -/
theorem fullKernel_ae (hi : FieldInputMeasurable) {κ : SurfaceKind} {x : RawSurfaceData Ω} (hx : IsSurface κ x)
    {T : CostUnits} (hl : HasSurfaceLimits x T) (K : Set ℂ) (U : Window) [IsFiniteMeasure (surfaceLaw .marks x)] :
    ∀ᵐ v ∂fieldInputLaw .marks x, ∀ a, (profileExperiment .marks x T K U).fullKernel a v =
      (condDistrib (fun s : Ω × S10.WallSample => restrictProfiles K (surfaceProfiles .marks x T s.1)) (fieldInput x)
        (surfaceLaw .marks x) v).map fun w => w a := by
  have hX := (hi κ Ω x hx .marks (by decide)).2.2.1
  have hZ : Measurable fun s : Ω × S10.WallSample => restrictProfiles K (surfaceProfiles .marks x T s.1) :=
    (P704.restrictProfiles_measurable K).comp ((hl .marks).2.1.comp measurable_fst)
  have hfin : IsFiniteMeasure (profileExperiment .marks x T K U).joint := by
    unfold profileExperiment; infer_instance
  refine ae_all_iff.2 fun a => ?_
  have h1 := condDistrib_comp (μ := surfaceLaw .marks x) hX hZ.aemeasurable
    (measurable_pi_apply a : Measurable fun w : SurfaceProfiles => w a)
  rw [S14.ProfileExperiment.fullKernel_of_finite]
  have e : condDistrib (fun z : FieldInput × (ℕ → LocalProfiles) => z.2 a) Prod.fst (profileExperiment .marks x T K U).joint =
      condDistrib ((fun w : SurfaceProfiles => w a) ∘ fun s : Ω × S10.WallSample =>
        restrictProfiles K (surfaceProfiles .marks x T s.1)) (fieldInput x) (surfaceLaw .marks x) := by
    refine condDistrib_eq ?_
    have hm : Measurable fun z : FieldInput × (ℕ → LocalProfiles) => (z.1,z.2 a) :=
      measurable_fst.prodMk ((measurable_pi_apply a).comp measurable_snd)
    exact AEMeasurable.map_map_of_aemeasurable hm.aemeasurable (hX.prodMk hZ.aemeasurable)
  filter_upwards [h1] with v hv
  rw [Kernel.map_apply _ (measurable_pi_apply a)] at hv
  rw [← hv]
  exact congrArg (fun k : Kernel FieldInput LocalProfiles => k v) e

theorem ptChart_measurable : Measurable (ptChart : Pt Ω → Ω × MosaicMarks) := measurable_fst.fst.prodMk measurable_snd

theorem ptLaw_chart (hi : FieldInputMeasurable) {κ : SurfaceKind} {x : RawSurfaceData Ω} (hx : IsSurface κ x) :
    (ptLaw x).map ptChart = x.primary.law.prod mosaicMarkLaw := by
  obtain ⟨h1, h2, -⟩ := hi κ Ω x hx .marks (by decide)
  have := Measure.map_prod_map (surfaceLaw .marks x) mosaicMarkLaw measurable_fst measurable_id
  rw [h2, Measure.map_id] at this
  exact this.symm

theorem ptLaw_fst : (ptLaw (Ω := Ω)) = fun x => (surfaceLaw .marks x).prod mosaicMarkLaw := rfl

theorem fst_ac (x : RawSurfaceData Ω) : (ptLaw x).map Prod.fst ≪ surfaceLaw .marks x :=
  Measure.quasiMeasurePreserving_fst.absolutelyContinuous

/-- Almost sure statements on all charts, at the sample itself. -/
theorem all_charts {κ : SurfaceKind} {x : RawSurfaceData Ω} {T : CostUnits} {F : LocalReaders} {L : BlockLimits Ω}
    (hx : IsSurfaceBlocks κ x T F L) {K : Set ℂ} {A : (c : FiniteChartCode) → Fin c.blocks → Ω × MosaicMarks → Prop}
    (h : ∀ c : FiniteChartCode, c.Separable → c.HasReservoir → ∀ b, ∀ᵐ s ∂allChartMeasure x.primary c,
      BlockProtects .marks x c b K s → A c b s) :
    ∀ᵐ s ∂x.primary.law.prod mosaicMarkLaw, ∀ c b, c.Separable → c.HasReservoir → GoodChart x c b K s → A c b s := by
  refine ae_all_iff.2 fun c => ae_all_iff.2 fun b => ?_
  by_cases hc : c.Separable ∧ c.HasReservoir
  · have hn : NullMeasurableSet (⋃ bound, stableChartEvent x.primary c bound) (x.primary.law.prod mosaicMarkLaw) :=
      NullMeasurableSet.iUnion fun bound => (hx.2.2.2.2.2.1.2.2 c bound).1
    filter_upwards [(ae_restrict_iff'₀ hn).1 (h c hc.1 hc.2 b)] with s hs _ _ hg
    exact hs hg.1 hg.2
  · exact ae_of_all _ fun s h1 h2 => absurd ⟨h1,h2⟩ hc

end One

section Two
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']

/-- The coupling of the charts under a lift. -/
theorem lift_charts (hi : FieldInputMeasurable) {κ κ' : SurfaceKind} {x : RawSurfaceData Ω} {y : RawSurfaceData Ω'}
    (hx : IsSurface κ x) (hy : IsSurface κ' y) {P : Measure (Fields × Fields)} {Λ : Measure (Pt Ω × Pt Ω')}
    (h : IsLift x y P Λ) :
    IsProbabilityMeasure (Λ.map (Prod.map ptChart ptChart)) ∧
      (Λ.map (Prod.map ptChart ptChart)).map Prod.fst ≪ x.primary.law.prod mosaicMarkLaw ∧
      (Λ.map (Prod.map ptChart ptChart)).map Prod.snd ≪ y.primary.law.prod mosaicMarkLaw := by
  have hm : Measurable (Prod.map (ptChart : Pt Ω → _) (ptChart : Pt Ω' → _)) :=
    ptChart_measurable.prodMap ptChart_measurable
  have := h.prob
  refine ⟨(Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance, ?_, ?_⟩
  · rw [Measure.map_map measurable_fst hm, ← ptLaw_chart hi hx]
    have := h.left.map (ptChart_measurable (Ω := Ω))
    rwa [Measure.map_map ptChart_measurable measurable_fst] at this
  · rw [Measure.map_map measurable_snd hm, ← ptLaw_chart hi hy]
    have := h.right.map (ptChart_measurable (Ω := Ω'))
    rwa [Measure.map_map ptChart_measurable measurable_snd] at this

/-- One signature: the kernels of L7.21 agree. -/
theorem kernels_of_signature (h21 : L7_21_kernels_actual) {κ κ' : SurfaceKind} {x : RawSurfaceData Ω}
    {y : RawSurfaceData Ω'} [IsFiniteMeasure x.primary.law] [IsFiniteMeasure y.primary.law] {Φ : UnitReading}
    {T : CostUnits} {L : BlockLimits Ω} {N : BlockLimits Ω'} {t : ℝ} (hΦ : IsProfileReading Φ)
    (hx : IsSurfaceBlocks κ x T (stageReaders Φ T) L) (hy : IsSurfaceBlocks κ' y T (stageReaders Φ T) N) (ht : 0 < t)
    (hr : Tendsto (fun j => y.primary.scale j / x.primary.scale j) atTop (𝓝 t)) {K : Set ℂ} (hK : IsCompact K)
    {U : Window} (Λ : Measure ((Ω × MosaicMarks) × (Ω' × MosaicMarks)))
    (h1 : Λ.map Prod.fst ≪ x.primary.law.prod mosaicMarkLaw) (h2 : Λ.map Prod.snd ≪ y.primary.law.prod mosaicMarkLaw) :
    ∀ᵐ q ∂Λ, (∃ c b, SamePieces x y 0 1 K U c b q ∧ SameEntries t L N c b q) →
      condDistrib (fun ω => restrictProfiles K (surfaceProfiles .marks x T ω)) (surfaceInput x) x.primary.law
          (surfaceInput x q.1.1) =
        condDistrib (fun ω => restrictProfiles K (surfaceProfiles .marks y T ω)) (surfaceInput y) y.primary.law
          (surfaceInput y q.2.1) := by
  obtain ⟨Q, Q', -, -, hQ, ha, hb⟩ := h21 κ κ' Ω Ω' x y Φ T L N t hΦ hx hy ht hr .marks (by decide) K hK
  have a1 := all_charts hx fun c hc hR b => ha c hc (fun _ _ => hR) b
  have b1 := all_charts hy fun c hc hR b => hb c hc (fun _ _ => hR) b
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable (h1.ae_le a1),
    ae_of_ae_map measurable_snd.aemeasurable (h2.ae_le b1)] with q ha hb
  rintro ⟨c, b, ⟨hc, hR, g1, g2, -, hp, -⟩, he⟩
  have hi : (fun w : ℂ => 0 + 1 * w) '' K = K := by simp
  rw [hi] at g1
  rw [ha c b hc hR g1, hb c b hc hR g2, ← hQ]
  congr 1
  refine Prod.ext rfl (Prod.ext he.symm ?_)
  change blockPlaces .marks x c b q.1 = blockPlaces .marks y c b q.2
  have hid : affineSphere 0 1 = id := by
    have : (fun w : ℂ => 0 + 1 * w) = id := by funext w; simp
    rw [affineSphere, this]; exact OnePoint.map_id
  rw [blockPlaces_eq, blockPlaces_eq]
  funext r i
  rw [hp r, hid]; rfl

end Two

end CriticalFK.P701
