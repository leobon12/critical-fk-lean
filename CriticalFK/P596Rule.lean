import CriticalFK.P596Law
import CriticalFK.P589Surface
import CriticalFK.I01TopActualSpatial

/-! P596. The rule for one chart of one surface with its blocks: at almost every marked
sample at which block β(i) covers K(i) for all i, the conditional law given X of the
profiles in the sets K(i) is the product of the laws which the blocks give. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P596
open I01

theorem ext_rect {A U ι : Type*} [Fintype ι] [MeasurableSpace A] [MeasurableSpace U]
    {θ η : Measure (A × (ι → U))} [IsFiniteMeasure θ]
    (h : ∀ B : Set A, MeasurableSet B → ∀ V : ι → Set U, (∀ i, MeasurableSet (V i)) →
      θ (B ×ˢ univ.pi V) = η (B ×ˢ univ.pi V)) : θ = η := by
  refine ext_of_generate_finite
    (image2 (· ×ˢ ·) {s : Set A | MeasurableSet s}
      (univ.pi '' univ.pi fun _ : ι => {s : Set U | MeasurableSet s})) ?_ ?_ ?_ ?_
  · exact (generateFrom_eq_prod MeasurableSpace.generateFrom_measurableSet generateFrom_pi
      isCountablySpanning_measurableSet
      (IsCountablySpanning.pi fun _ => isCountablySpanning_measurableSet)).symm
  · exact MeasurableSpace.isPiSystem_measurableSet.prod isPiSystem_pi
  · rintro _ ⟨B, hB, _, ⟨V, hV, rfl⟩, rfl⟩
    exact h B hB V fun i => hV i trivial
  · simpa using h univ .univ (fun _ => univ) fun _ => .univ

instance seedsLaw_prob : IsProbabilityMeasure seedsLaw := by
  have : IsProbabilityMeasure seedLaw := ⟨by simp [seedLaw]⟩
  unfold seedsLaw; infer_instance
instance markLaw_sfinite : SFinite mosaicMarkLaw := by unfold mosaicMarkLaw; infer_instance

theorem stable_iff {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) (c : FiniteChartCode)
    (bound : ℕ) (z : Ω × MosaicMarks) : z ∈ stableChartEvent p c bound ↔
      (∃ n, z ∈ stableChartEvent p c n) ∧ ∀ i ∈ z.2.2, i ≤ bound := by
  constructor
  · intro h
    obtain ⟨j, hj⟩ := Eventually.exists h
    exact ⟨⟨bound, h⟩, hj.1.2⟩
  · rintro ⟨⟨n, hn⟩, hb⟩
    exact Eventually.mono hn fun j hj => ⟨⟨hj.1.1, hb⟩, hj.2⟩

theorem measurable_bounded (bound : ℕ) :
    MeasurableSet {a : SurfaceInput × MosaicMarks | ∀ i ∈ a.2.2, i ≤ bound} :=
  (measurable_snd.comp measurable_snd) (MeasurableSet.of_discrete (s := {l : List ℕ | ∀ i ∈ l, i ≤ bound}))

/-- The product rule (7.2) at one chart, as the hypothesis of the next theorem. -/
def ProductRule {Ω : Type} [MeasurableSpace Ω] (x : RawSurfaceData Ω) (L : BlockLimits Ω)
    (c : FiniteChartCode) (N : Fin c.blocks → Kernel EntryData BlockPayload) : Prop :=
  (∀ b, Measurable (entryData c b)) ∧
  ∀ bound : ℕ, ∀ A : Set ((SurfaceInput × MosaicMarks) × ChartCut c), MeasurableSet A →
    ∀ V : Fin c.blocks → Set BlockPayload, (∀ b, MeasurableSet (V b)) →
      limitChartMeasure x.primary c bound
          {z | (markedInput x z,L.cut c z) ∈ A ∧ ∀ b, (L.actual c b z).2 ∈ V b} =
        ∫⁻ z in {z | (markedInput x z,L.cut c z) ∈ A}, ∏ b, N b (entryData c b (L.cut c z)) (V b)
          ∂limitChartMeasure x.primary c bound

theorem chart_rule (hC : ChartsFromInput) {κ : SurfaceKind} {Ω : Type} [MeasurableSpace Ω]
    {x : RawSurfaceData Ω} [IsFiniteMeasure x.primary.law] {T : CostUnits} {Φ : UnitReading}
    {L : BlockLimits Ω} (hx : IsSurfaceBlocks κ x T (stageReaders Φ T) L) {g : ReadChart}
    (hg : g ≠ .finite) {c : FiniteChartCode} (hc : c.Separable)
    (N : Fin c.blocks → Kernel EntryData BlockPayload) [∀ b, IsMarkovKernel (N b)]
    (hN : ProductRule x L c N) {ι : Type} [Fintype ι] {β : ι → Fin c.blocks}
    (hβ : Function.Injective β) {K : ι → Set ℂ} (hK : ∀ i, IsCompact (K i))
    {R : ι → ProfileReaders} (hR : ∀ i, ReadsProfiles Φ g (K i) (R i)) :
    ∀ᵐ z ∂allChartMeasure x.primary c, (∀ i, BlockProtects g x c (β i) (K i) z) →
      (condDistrib (surfaceProfiles g x T) (surfaceInput x) x.primary.law (surfaceInput x z.1)).map
          (fun v i => restrictProfiles (K i) v) =
        Measure.pi fun i => (N (β i) (entryData c (β i) (L.cut c z))).map
          fun u => R i c (β i) (localSignature g x L c (β i) z,u) := by
  have hX := (P589.SurfaceInputMeasurable_of κ Ω x hx.1).2
  have hV : Measurable (surfaceProfiles g x T) := (hx.2.2.1 g).2.1
  obtain ⟨⟨S, hS, hSe⟩, ⟨C, hCm, hCe⟩, hW⟩ := hC κ Ω x T _ L hx c hc
  choose W hWm hWe using fun b => (hW g hg b).1
  choose S' hS'm hS'e using fun i => (hW g hg (β i)).2 (K i) (hK i)
  rw [ae_allCharts]
  intro bound
  have hfin : IsFiniteMeasure (limitChartMeasure x.primary c bound) :=
    (hx.2.2.2.2.2.1.2.2 c bound).2.1
  have hYm : Measurable fun z => fun b => (L.actual c b z).2 :=
    measurable_pi_iff.2 fun b => (hx.2.2.2.2.2.1.1 c b).snd
  let e : Fin c.blocks → SurfaceInput × MosaicMarks → EntryData := fun b => entryData c b ∘ C
  have hem : ∀ b, Measurable (e b) := fun b => (hN.1 b).comp hCm
  let k : Kernel (SurfaceInput × MosaicMarks) (Fin c.blocks → BlockPayload) :=
    F08.piKernel fun b => (N b).comap (e b) (hem b)
  let h : (SurfaceInput × MosaicMarks) × (Fin c.blocks → BlockPayload) → ι → SurfaceProfiles :=
    fun q i => R i c (β i) ((localNumber ⟨c,β i⟩,e (β i) q.1,W (β i) q.1),q.2 (β i))
  have hh : Measurable h := measurable_pi_iff.2 fun i => ((hR i).1 c (β i)).comp
    ((measurable_const.prodMk (((hem (β i)).comp measurable_fst).prodMk
      ((hWm (β i)).comp measurable_fst))).prodMk ((measurable_pi_apply (β i)).comp measurable_snd))
  have hj : Measurable fun (v : SurfaceProfiles) (i : ι) => restrictProfiles (K i) v := by
    unfold restrictProfiles; fun_prop
  have hle : limitChartMeasure x.primary c bound ≤ allChartMeasure x.primary c :=
    Measure.restrict_mono_set _ (subset_iUnion _ bound)
  have hw : AEMeasurable (markedInput x) (limitChartMeasure x.primary c bound) :=
    ((hX.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).prodMk
      measurable_snd.aemeasurable).mono_measure Measure.restrict_le_self
  have hE : ∀ᵐ z ∂x.primary.law.prod mosaicMarkLaw, z ∈ stableChartEvent x.primary c bound ↔
      (surfaceInput x z.1,z.2) ∈ S ∩ {a | ∀ i ∈ a.2.2, i ≤ bound} := by
    filter_upwards [hSe] with z hz
    rw [stable_iff, hz]
    rfl
  have hlaw : (limitChartMeasure x.primary c bound).map
      (fun z => (markedInput x z,fun b => (L.actual c b z).2)) =
        ((limitChartMeasure x.primary c bound).map (markedInput x)) ⊗ₘ k := by
    refine ext_rect fun B hB V hV' => ?_
    have hp : MeasurableSet (univ.pi V) := .univ_pi hV'
    rw [Measure.map_apply_of_aemeasurable (hw.prodMk hYm.aemeasurable) (hB.prod hp),
      Measure.compProd_apply_prod hB hp, Measure.restrict_map_of_aemeasurable hw hB,
      lintegral_map' (k.measurable_coe hp).aemeasurable (hw.mono_measure Measure.restrict_le_self)]
    have hr := hN.2 bound (B ×ˢ univ) (hB.prod .univ) V hV'
    simp only [mem_prod, mem_univ, and_true] at hr
    have e1 : (fun z => (markedInput x z,fun b => (L.actual c b z).2)) ⁻¹' B ×ˢ univ.pi V =
        {z | markedInput x z ∈ B ∧ ∀ b, (L.actual c b z).2 ∈ V b} := by
      ext z; simp [Set.mem_pi]
    rw [e1, hr]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae (Measure.absolutelyContinuous_of_le hle |>.ae_le hCe)] with z hz
    rw [hz]
    exact (Measure.pi_pi _ _).symm
  have hfin' : IsFiniteMeasure ((x.primary.law.prod mosaicMarkLaw).restrict
      (stableChartEvent x.primary c bound)) := hfin
  have hmain := kernel_of_payload x.primary.law mosaicMarkLaw hX hV.aemeasurable
    (E := stableChartEvent x.primary c bound) (hS.inter (measurable_bounded bound)) hE k
    (Y := fun z b => (L.actual c b z).2) hYm.aemeasurable hlaw hh hj
    (S' := ⋂ i, S' i) (.iInter hS'm) ?_
  · have ha := Measure.absolutelyContinuous_of_le hle
    have h1 : ∀ᵐ z ∂limitChartMeasure x.primary c bound, ∀ i,
        BlockProtects g x c (β i) (K i) z ↔ markedInput x z ∈ S' i :=
      ae_all_iff.2 fun i => ha.ae_le (hS'e i)
    have h2 : ∀ᵐ z ∂limitChartMeasure x.primary c bound, ∀ i,
        blockPlaces g x c (β i) z = W (β i) (markedInput x z) :=
      ae_all_iff.2 fun i => ha.ae_le (hWe (β i))
    filter_upwards [hmain, h1, h2, ha.ae_le hCe] with z hz h1 h2 h3 hp
    refine (hz (mem_iInter.2 fun i => (h1 i).1 (hp i))).trans ?_
    have := pi_map_select (fun b => N b (e b (markedInput x z))) hβ
      (h := fun i u => R i c (β i)
        ((localNumber ⟨c,β i⟩,e (β i) (markedInput x z),W (β i) (markedInput x z)),u))
      fun i => ((hR i).1 c (β i)).comp measurable_prodMk_left
    refine this.trans ?_
    congr 1
    funext i
    simp only [localSignature, h2 i, h3]
    rfl
  · have ha := Measure.absolutelyContinuous_of_le hle
    have h0 : ∀ᵐ z ∂limitChartMeasure x.primary c bound, ∀ i, BlockProtects g x c (β i) (K i) z →
        R i c (β i) (localSignature g x L c (β i) z,(L.actual c (β i) z).2) =
          restrictProfiles (K i) (surfaceProfiles g x T z.1) :=
      ae_all_iff.2 fun i => ha.ae_le ((hR i).2.2 κ Ω x T L hx c hc (β i))
    have h1 : ∀ᵐ z ∂limitChartMeasure x.primary c bound, ∀ i,
        BlockProtects g x c (β i) (K i) z ↔ markedInput x z ∈ S' i :=
      ae_all_iff.2 fun i => ha.ae_le (hS'e i)
    have h2 : ∀ᵐ z ∂limitChartMeasure x.primary c bound, ∀ i,
        blockPlaces g x c (β i) z = W (β i) (markedInput x z) :=
      ae_all_iff.2 fun i => ha.ae_le (hWe (β i))
    filter_upwards [h0, h1, h2, ha.ae_le hCe] with z h0 h1 h2 h3 hp
    funext i
    refine Eq.trans ?_ (h0 i ((h1 i).2 (mem_iInter.1 hp i)))
    simp only [localSignature, h2 i, h3]
    rfl

#print axioms chart_rule

end CriticalFK.P596
