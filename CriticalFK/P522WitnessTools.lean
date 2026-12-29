import CriticalFK.P522Slabs

noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped Classical ENNReal NNReal
namespace CriticalFK.P522

/-- The four scalar readouts, with the nondegeneracy needed to choose
continuity values for their ratios. -/
def WitnessReaders {Ω : Type} [MeasurableSpace Ω] {O : Window} {W : ℕ → Type}
    (μ : Measure Ω) (E : S17.PassageData Ω O W) (d : Ω → P02.Distance O)
    (v : S18.Witness O) : Prop :=
  AEMeasurable (fun ω => v.length (d ω)) μ ∧
  AEMeasurable (fun ω => v.exit (d ω) v.p₀) μ ∧
  AEMeasurable (fun ω => v.exit (d ω) v.p₁) μ ∧
  AEMeasurable (fun ω => S17.F_U E ω v.U v.p₀ v.p₁) μ ∧
  ∀ᵐ ω ∂μ, 0 < v.length (d ω) ∧ v.length (d ω) < ∞

theorem WitnessReaders.event_null {Ω : Type} [MeasurableSpace Ω]
    {O : Window} {W : ℕ → Type} {μ : Measure Ω}
    {E : S17.PassageData Ω O W} {d : Ω → P02.Distance O} {v : S18.Witness O}
    (h : WitnessReaders μ E d v) (C η : ℝ) :
    NullMeasurableSet (v.event E d C η) μ :=
  (nullMeasurableSet_lt aemeasurable_const h.1).inter
    ((nullMeasurableSet_lt h.1 aemeasurable_const).inter
      ((nullMeasurableSet_lt (h.1.const_mul _) h.2.1).inter
        ((nullMeasurableSet_lt (h.1.const_mul _) h.2.2.1).inter
          (nullMeasurableSet_lt (h.1.const_mul _) h.2.2.2.1))))

theorem WitnessReaders.mono_ac {Ω : Type} [MeasurableSpace Ω]
    {O : Window} {W : ℕ → Type} {μ ν : Measure Ω}
    {E : S17.PassageData Ω O W} {d : Ω → P02.Distance O} {v : S18.Witness O}
    (h : WitnessReaders μ E d v) (hν : ν ≪ μ) : WitnessReaders ν E d v :=
  ⟨h.1.mono_ac hν, h.2.1.mono_ac hν, h.2.2.1.mono_ac hν,
    h.2.2.2.1.mono_ac hν, h.2.2.2.2.filter_mono hν.ae_le⟩

/-- The continuity-value output on an already selected probability law.
It contains no slab selection or optimum assertion. -/
def ContinuityWitness {Ω : Type} [MeasurableSpace Ω] {O : Window} {W : ℕ → Type}
    (μ : Measure Ω) (E : S17.PassageData Ω O W) (d : Ω → P02.Distance O)
    (C η₀ η : ℝ) (v : S18.Witness O) : Prop :=
  0 < η ∧ η < η₀ ∧ v.Safe ∧ NullMeasurableSet (v.event E d C η) μ ∧
  0 < μ (v.event E d C η) ∧
  μ {ω | v.length (d ω) = ENNReal.ofReal v.A} = 0 ∧
  μ {ω | v.length (d ω) = ENNReal.ofReal v.A₁} = 0 ∧
  (∀ p ∈ ({v.p₀,v.p₁} : Set O),
    μ {ω | v.exit (d ω) p = ENNReal.ofReal v.s₀ * v.length (d ω)} = 0) ∧
  μ {ω | S17.F_U E ω v.U v.p₀ v.p₁ =
    ENNReal.ofReal (C - η) * v.length (d ω)} = 0

theorem ContinuityWitness.to_spec {Ω : Type} [MeasurableSpace Ω]
    {x : I01.OrdinaryData Ω} {ξ : Ioi (0 : ℝ)} {D : ST2.DGMetric}
    {C η₀ η : ℝ} {v : S18.Witness I01.prototypeChart.1} {k : ℕ}
    (hp : IsProbabilityMeasure (I01.ordinarySlabLaw x k))
    (h : ContinuityWitness (I01.ordinarySlabLaw x k) (x.passage ξ.val 0)
      (x.metric ξ D) C η₀ η v) :
    I01.OrdinaryWitnessSpec x ξ D C η₀ (η,v,k) := by
  refine ⟨h.1, h.2.1, hp, h.2.2.1, h.2.2.2.1, ?_, h.2.2.2.2.2⟩
  rw [measure_core h.2.2.2.1]
  exact h.2.2.2.2.1

/-- Only the structural initial clauses of ExtractionInput are used here.
In particular this survives removal of raw prototype convergence. -/
theorem extraction_readers (hi : I01.OrdinaryExtractionInput)
    {ξ : Ioi (0 : ℝ)} {D : ST2.DGMetric} (hD : ST2.IsCriticalDG ξ D)
    {Ω : Type} [MeasurableSpace Ω] (x : I01.OrdinaryExtractions Ω) :
    Measurable (x.val.metric ξ D) ∧ S17.MeasurableReader (x.val.passage ξ.val 0) ∧
    ∀ᵐ ω ∂x.val.law, P02.IsLocalLengthMetric (x.val.metric ξ D ω) := by
  obtain ⟨α, q, a, b, -, -, -, -, -, h⟩ := hi ξ D hD
  have hx := h Ω x
  exact ⟨hx.2.1, (hx.2.2.2.1 0).2.1, hx.2.2.2.2.1.mono fun _ hω => hω.1⟩

/-- Countable deterministic tests turn failure of an almost sure bound into
one positive-probability test; no measurable union of arbitrary witnesses. -/
theorem positive_test {Ω V : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (T : Set V) (hT : T.Countable) (E : V → Set Ω) (P : Ω → Prop)
    (h : ∀ᵐ ω ∂μ, (∀ v ∈ T, ω ∉ E v) → P ω) (hn : ¬ ∀ᵐ ω ∂μ, P ω) :
    ∃ v ∈ T, 0 < μ (E v) := by
  by_contra hc
  have hz : ∀ v ∈ T, μ (E v) = 0 := by
    intro v hv
    exact le_antisymm (le_of_not_gt fun hp => hc ⟨v,hv,hp⟩) bot_le
  haveI : Countable T := hT.to_subtype
  have hall : ∀ᵐ ω ∂μ, ∀ v : T, ω ∉ E v :=
    ae_all_iff.2 fun v => measure_eq_zero_iff_ae_notMem.1 (hz v v.property)
  apply hn
  filter_upwards [h, hall] with ω hω htests
  exact hω fun v hv => htests ⟨v,hv⟩

end CriticalFK.P522
