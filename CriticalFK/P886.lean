import CriticalFK.P886Cells
import CriticalFK.P597Plan

/-! P886: one finite measure with exactly the null sets of all protecting signatures. The event
`BlockProtects` is not claimed to be measurable: `Measure.restrict` to an arbitrary set has the
right values on measurable sets, and only the signature has to be Borel. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P886
open I01 P597

/-- Countably many finite measures have a finite positive mixture. -/
theorem exists_mixture {ι E : Type*} [Countable ι] [MeasurableSpace E] (m : ι → Measure E)
    (h : ∀ i, IsFiniteMeasure (m i)) :
    ∃ μ : Measure E, IsFiniteMeasure μ ∧
      ∀ A, MeasurableSet A → (μ A = 0 ↔ ∀ i, m i A = 0) := by
  obtain ⟨δ,hδ,hsum⟩ := ENNReal.exists_pos_tsum_mul_lt_of_countable one_ne_zero
    (fun i => m i univ) (fun i => (h i).measure_univ_lt_top.ne)
  refine ⟨Measure.sum fun i => (δ i : ℝ≥0∞) • m i,⟨?_⟩,fun A hA => ?_⟩
  · rw [Measure.sum_apply _ MeasurableSet.univ]
    simp only [Measure.smul_apply, smul_eq_mul]
    simp only [mul_comm (m _ univ)] at hsum
    exact hsum.trans ENNReal.one_lt_top
  · rw [Measure.sum_apply _ hA, ENNReal.tsum_eq_zero]
    refine forall_congr' fun i => ?_
    simp only [Measure.smul_apply, smul_eq_mul, mul_eq_zero, ENNReal.coe_eq_zero, (hδ i).ne',
      false_or]

/-- The restriction to an event which need not be measurable. -/
theorem restrict_map_null {X E : Type*} [MeasurableSpace X] [MeasurableSpace E] (m : Measure X)
    (p : X → Prop) {f : X → E} (hf : Measurable f) {A : Set E} (hA : MeasurableSet A) :
    ((m.restrict {z | p z}).map f) A = 0 ↔ ∀ᵐ z ∂m, p z → f z ∉ A := by
  rw [Measure.map_apply hf hA, Measure.restrict_apply (hf hA), ae_iff]
  have : {z | ¬ (p z → f z ∉ A)} = f ⁻¹' A ∩ {z | p z} := by
    ext z
    simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage]
    tauto
  rw [this]

theorem surface_borel {Ω : Type} [MeasurableSpace Ω] (κ : SurfaceKind) (x : RawSurfaceData Ω)
    (h : IsSurface κ x) : (∀ j, Measurable (x.primary.finite j)) ∧ Measurable x.sphere ∧
      HasMeasurableCharts x.primary := by
  cases κ with
  | free => exact ⟨fun j => (h.1.1.1.2.1 j).2.1,h.1.2.1,h.2.1⟩
  | unit n => exact ⟨fun j => (h.1.2.2.1 j).1,h.2.2.1,h.2.2.2.2.2.2.2.2.1⟩

/-- The second clause of `SignatureControl` follows from the first one. A measurable null set
contains the exceptional signatures, so equality of kernels need not be a measurable event. -/
theorem transfer {κ : SurfaceKind} {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω}
    [IsFiniteMeasure x.primary.law] {T : CostUnits} {L : BlockLimits Ω} {g : ReadChart}
    {K : Set ℂ} {μ : Measure LocalSignature}
    (h : ∀ E : Set LocalSignature, MeasurableSet E → μ E = 0 →
      ∀ c : FiniteChartCode, c.Separable → (∀ n, κ = .unit n → c.HasReservoir) → ∀ b,
        ∀ᵐ z ∂allChartMeasure x.primary c,
          BlockProtects g x c b K z → localSignature g x L c b z ∉ E)
    (Q Q' : Kernel LocalSignature SurfaceProfiles) (hQ : ∀ᵐ σ ∂μ, Q σ = Q' σ)
    (hr : ProfileRep κ x T L g K Q) : ProfileRep κ x T L g K Q' := by
  intro c hc hn b
  filter_upwards [hr c hc hn b, h _ (measurableSet_toMeasurable μ {σ | ¬ Q σ = Q' σ})
    ((measure_toMeasurable _).trans hQ) c hc hn b] with z h1 h2 hp
  rw [h1 hp]
  by_contra hne
  exact h2 hp (subset_toMeasurable _ _ hne)

/-- **Gap5 of the plan P597.** -/
theorem Gap5_of : CriticalFK.P597.Gap5 := by
  intro he κ Ω _ x _ Φ T L hΦ hx g hg K hK
  obtain ⟨N,-,-,hN⟩ := he L.reference
  obtain ⟨hf,hs,hc⟩ := surface_borel κ x hx.1
  have hact : ActualBlockLimits x.primary (stageReaders Φ T) L := hx.2.2.2.2.2.1
  have hsig : ∀ c : FiniteChartCode, c.Separable → (∀ n, κ = .unit n → c.HasReservoir) →
      ∀ b, Measurable (localSignature g x L c b) := fun c h1 h2 b =>
    measurable_const.prodMk (((hN κ Ω x T _ L hx rfl c h1 h2).1 b |>.comp (hact.2.1 c)).prodMk
      (blockPlaces_measurable x hf hc hs g c b))
  let ι := (Σ c : {c : FiniteChartCode // c.Separable ∧ ∀ n, κ = .unit n → c.HasReservoir},
    Fin c.1.blocks) × ℕ
  let m : ι → Measure LocalSignature := fun i =>
    ((limitChartMeasure x.primary i.1.1.1 i.2).restrict
      {z | BlockProtects g x i.1.1.1 i.1.2 K z}).map (localSignature g x L i.1.1.1 i.1.2)
  have hm : ∀ i, IsFiniteMeasure (m i) := fun i => by
    have := (hact.2.2 i.1.1.1 i.2).2.1
    infer_instance
  obtain ⟨μ,hμ,hnull⟩ := exists_mixture m hm
  have key : ∀ E : Set LocalSignature, MeasurableSet E →
      (μ E = 0 ↔ ∀ c : FiniteChartCode, c.Separable → (∀ n, κ = .unit n → c.HasReservoir) → ∀ b,
        ∀ᵐ z ∂allChartMeasure x.primary c,
          BlockProtects g x c b K z → localSignature g x L c b z ∉ E) := by
    intro E hE
    rw [hnull E hE]
    simp only [ae_allCharts]
    constructor
    · intro h c h1 h2 b bound
      exact (restrict_map_null _ _ (hsig c h1 h2 b) hE).1 (h (⟨⟨c,h1,h2⟩,b⟩,bound))
    · rintro h ⟨⟨⟨c,h1,h2⟩,b⟩,bound⟩
      exact (restrict_map_null _ _ (hsig c h1 h2 b) hE).2 (h c h1 h2 b bound)
  exact ⟨μ,hμ,key,fun Q Q' _ _ hQ hr => transfer (fun E hE h0 => (key E hE).1 h0) Q Q' hQ hr⟩

end CriticalFK.P886
