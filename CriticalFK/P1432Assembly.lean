import CriticalFK.P545Plan
import CriticalFK.P701Weyl

/-! P1432: the one-surface reduction needs neither common block extractions
nor conversion of entries between different units. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1432
open I01 P701

/-- The charts may have different exterior addresses; their local signatures agree. -/
def MatchingCharts {Ω : Type} [MeasurableSpace Ω] (x : RawSurfaceData Ω)
    (L : BlockLimits Ω) (K : Set ℂ) (q : (Ω × MosaicMarks) × (Ω × MosaicMarks)) : Prop :=
  ∃ (c d : FiniteChartCode) (b : Fin c.blocks) (e : Fin d.blocks),
    c.Separable ∧ c.HasReservoir ∧ d.Separable ∧ d.HasReservoir ∧
    GoodChart x c b K q.1 ∧ GoodChart x d e K q.2 ∧
    localSignature .marks x L c b q.1 = localSignature .marks x L d e q.2

/-- The geometric step, before applying any conditional profile kernel. -/
def WallCharts : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω) (T : CostUnits)
    (F : LocalReaders) (L : BlockLimits Ω), IsSurfaceBlocks .free x T F L →
    ∀ (K : Set ℂ) (U : Window), IsCompact K →
    ∀ P : Measure (Fields × Fields), IsProbabilityMeasure P →
      P.map Prod.fst ≪ fieldsLaw x → P.map Prod.snd ≪ fieldsLaw x →
      (∀ᵐ p ∂P, S16.localFields U p.1 = S16.localFields U p.2 ∧
        ∃ wall side, S16.WholeWallAround p.1 K U wall side) →
      ∃ Λ : Measure (Pt Ω × Pt Ω), IsLift x x P Λ ∧
        ∀ᵐ q ∂Λ, MatchingCharts x L K (ptChart q.1,ptChart q.2)

theorem kernels_of_matching (h20 : L7_20_kernels_actual) {Ω : Type} [MeasurableSpace Ω]
    {x : RawSurfaceData Ω} [IsFiniteMeasure x.primary.law] {T : CostUnits} {Φ : UnitReading}
    {L : BlockLimits Ω} (hΦ : IsProfileReading Φ)
    (hx : IsSurfaceBlocks .free x T (stageReaders Φ T) L) {K : Set ℂ} (hK : IsCompact K)
    (Λ : Measure ((Ω × MosaicMarks) × (Ω × MosaicMarks)))
    (h1 : Λ.map Prod.fst ≪ x.primary.law.prod mosaicMarkLaw)
    (h2 : Λ.map Prod.snd ≪ x.primary.law.prod mosaicMarkLaw) :
    ∀ᵐ q ∂Λ, MatchingCharts x L K q →
      condDistrib (fun ω => restrictProfiles K (surfaceProfiles .marks x T ω)) (surfaceInput x)
        x.primary.law (surfaceInput x q.1.1) =
      condDistrib (fun ω => restrictProfiles K (surfaceProfiles .marks x T ω)) (surfaceInput x)
        x.primary.law (surfaceInput x q.2.1) := by
  obtain ⟨R, -, hR⟩ := h20 Φ hΦ .marks (by decide) K hK L.reference
  have hall := all_charts hx fun c hc hres b =>
    hR .free Ω x T L hx rfl c hc (fun _ h => by cases h) b
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable (h1.ae_le hall),
    ae_of_ae_map measurable_snd.aemeasurable (h2.ae_le hall)] with q a b
  rintro ⟨c, d, i, j, hc, hr, hd, hs, hci, hdj, he⟩
  rw [a c i hc hr hci, b d j hd hs hdj, he]

theorem SharedWall_of_charts (hw : WallCharts) (hb : SurfaceBlockExtractionExists)
    (hr : L7_20_readout_actual) (hk : L7_20_kernels_actual) (hi : FieldInputMeasurable) :
    CriticalFK.P545.Gap1 := by
  intro Ω _ x T hx hT hl K U hK P hP p1 p2 hp
  obtain ⟨Φ, hΦ⟩ := hr
  obtain ⟨r, Ω', _, y, L, -, -, e, hy⟩ :=
    hb .free Ω x T (stageReaders Φ T) hx hT hl (fun j c b => hΦ.1 _ c b)
  have hy' : IsSurfaceBlocks .free y (T.restrict r) (stageReaders Φ (T.restrict r)) L := hy
  have fx := input_congr hi hx hy'.1 hl hy'.2.2.1 e
  have dx := experiment_congr hi hx hy'.1 hl hy'.2.2.1 e K U
  have fy : fieldsLaw y = fieldsLaw x := by unfold fieldsLaw; rw [fx]
  obtain ⟨Λ, hΛ, hch⟩ := hw Ω' y _ _ L hy' K U hK P hP (fy ▸ p1) (fy ▸ p2) hp
  obtain ⟨am, a1, -, -, a4, a5⟩ := inputs_facts hi hy'.1 hy'.1 hΛ
  have := (P589.surface_core _ y hy'.1).1
  have := (hi _ _ y hy'.1 .marks (by decide)).1
  refine ⟨inputs y y Λ, a1, fx ▸ a4, fx ▸ a5, ?_⟩
  rw [← dx]
  have hm : MeasurableSet {q : FieldInput × FieldInput | ∀ a,
      (profileExperiment .marks y (T.restrict r) K U).fullKernel a q.1 =
      (profileExperiment .marks y (T.restrict r) K U).fullKernel a q.2} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun a => kernel_eq_measurable _ _
  refine (ae_map_iff am hm).2 ?_
  obtain ⟨-, l1, l2⟩ := lift_charts hi hy'.1 hy'.1 hΛ
  have hcm : Measurable (Prod.map (ptChart : Pt Ω' → _) (ptChart : Pt Ω' → _)) :=
    ptChart_measurable.prodMap ptChart_measurable
  have hker := ae_of_ae_map hcm.aemeasurable
    (kernels_of_matching hk hΦ hy' hK (Λ.map (Prod.map ptChart ptChart)) l1 l2)
  have hg := P704.given_fieldInput hi hy'.1 (g := .marks) (by decide)
    ((P704.restrictProfiles_measurable K).comp (hy'.2.2.1 .marks).2.1)
  have ux := (left_quasi hΛ).ae hg
  have uy := (right_quasi hΛ).ae hg
  have hY := (hi _ _ y hy'.1 .marks (by decide)).2.2.1
  have hf := ae_of_ae_map hY (fullKernel_ae hi hy'.1 hy'.2.2.1 K U)
  have vx := (left_quasi hΛ).ae hf
  have vy := (right_quasi hΛ).ae hf
  filter_upwards [hch, hker, ux, uy, vx, vy] with q hc h1 h2 h3 h4 h5 a
  refine (h4 a).trans (Eq.trans ?_ (h5 a).symm)
  exact congrArg (fun m : Measure SurfaceProfiles => m.map fun w => w a)
    (h2.trans ((h1 hc).trans h3.symm))

end CriticalFK.P1432

#print axioms CriticalFK.P1432.SharedWall_of_charts
