import CriticalFK.P522WitnessTools
import CriticalFK.P522GeodesicTools

/-! Independent analytic obligations for the ordinary witness and geodesic.
The measurable core, height slabs, optimum contradiction, choice bookkeeping,
and standard-Borel selection are proved in the imported P522 modules. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped Classical ENNReal NNReal
namespace CriticalFK.P522

/-- Reduce absence of near-saturating tests to an improved upper bound using
a countable family of protected domains and anchors. Use the corrected finite-C
I01.E9_9_localization, S17.L9_4 endpoint continuity, and P521Follow.localization_at.
Choose rational domain data inside the actual chart; never include its punctures.
This only constructs countable tests, without probability or threshold selection. -/
def Gap1 : Prop :=
  ∀ (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric), ST2.IsCriticalDG ξ D →
    ∀ (Ω : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω]
      (x : I01.OrdinaryExtractions Ω), (x.val.passage ξ.val 0).DivergingUnits →
      0 < (x.val.comparison ξ D).C 0 → (x.val.comparison ξ D).C 0 < ∞ →
      let C := ((x.val.comparison ξ D).C 0).toReal
      ∀ η : ℝ, 0 < η → η < C →
        ∃ T : Set (S18.Witness I01.prototypeChart.1), T.Countable ∧
          (∀ v ∈ T, v.Safe ∧ S17.SameComponent v.W v.p₀ v.p₁) ∧
          ∀ᵐ ω ∂x.val.law,
            (∀ v ∈ T, ω ∉ v.event (x.val.passage ξ.val 0) (x.val.metric ξ D) C η) →
            S17.UpperAt (x.val.passage ξ.val 0) (x.val.metric ξ D ω)
              (Real.toNNReal (C - η / 2)) ω

/-- Give Borel versions of internal length and the two exit distances, and
completed measurability of the certificate budget. P373Internal.internal_eq_chains
and measurable_chains handle internal distances; P363Measurable.measurableSet_F_U_lt
handles the budget. Take a dense sequence in the open set W minus K for exits.
SameComponent and the local length topology give finite positive anchor distance. -/
def Gap2 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω]
    (O : Window) (W : ℕ → Type) (μ : Measure Ω), IsProbabilityMeasure μ →
    ∀ (E : S17.PassageData Ω O W) (d : Ω → P02.Distance O) (v : S18.Witness O),
      S17.MeasurableReader E → Measurable d →
      (∀ᵐ ω ∂μ, P02.IsLocalLengthMetric (d ω)) →
      v.Safe → S17.SameComponent v.W v.p₀ v.p₁ → WitnessReaders μ E d v

/-- Refine only four real thresholds on a fixed law, keeping the domains and
anchors unchanged. Use countability of positive-mass level sets for length and
the three ratios (two exits and the budget divided by positive finite length).
Cover positive lengths by intervals with A < A1 < 2*A, retain one positive event,
and choose nearby non-atomic levels and eta below eta0. P522WitnessTools supplies
event_null; no localization or slab work is needed. -/
def Gap3 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (O : Window) (W : ℕ → Type)
    (μ : Measure Ω), IsProbabilityMeasure μ →
    ∀ (E : S17.PassageData Ω O W) (d : Ω → P02.Distance O) (v : S18.Witness O)
      (C η η₀ : ℝ), v.Safe → WitnessReaders μ E d v →
      0 < η → η < η₀ → η₀ < C → 0 < μ (v.event E d C η) →
      ∃ η' A A₁ s₀ : ℝ,
        ContinuityWitness μ E d C η₀ η' {v with A := A, A₁ := A₁, s₀ := s₀}

/-- Deterministic compact attainment only. Strict exit safety confines a
minimizing sequence to K; apply Arzela--Ascoli in the length metric, then
arclength parametrization and constant extension. P02Length.curveLength_eq_library
and P02InternalLocal.internalDistance_locally_eq supply the length infrastructure.
No probability, uniqueness, certificate, or selection assertion is included. -/
def Gap4 : Prop :=
  ∀ (O : Window) (d : P02.Distance O) (v : S18.Witness O),
    P02.IsLocalLengthMetric d → v.Safe →
    ENNReal.ofReal v.A < v.length d → v.length d < ENNReal.ofReal v.A₁ →
    ENNReal.ofReal v.s₀ * v.length d < v.exit d v.p₀ →
    ENNReal.ofReal v.s₀ * v.length d < v.exit d v.p₁ →
    ∃ γ : C(ℝ,O), ProtectedArc v d γ

/-- Code the geodesic graph on one full-measure set, without selecting paths.
Use P373Internal.internal_eq_chains and measurable_chains, and a Borel version
of the metric on its local-length locus. ArcGeodesic can then be tested at
rational times, including the variable endpoint time, with continuity extending
the tests to all times. Range in compact K is likewise a countable test. -/
def Gap5 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω]
    (O : Window) (μ : Measure Ω), IsProbabilityMeasure μ →
    ∀ (d : Ω → P02.Distance O) (v : S18.Witness O), Measurable d →
      (∀ᵐ ω ∂μ, P02.IsLocalLengthMetric (d ω)) → v.Safe → BorelArcGraph μ d v

/-- Uniqueness for fixed deterministic anchors in the internal open domain.
Adapt SupercriticalLQGUniqueness/Uniqueness/Geodesics/Uniqueness/AmplitudeSet.lean
(badSetGeodesic_amplitudes_subsingleton) and CountableUnique.lean to internal W:
countably many smooth bumps distinguish distinct geodesics, and Cameron--Martin
absolute continuity plus Fubini removes their tie amplitudes. Transport to the
ordinary field using its full-field measure class and P8_9; no existence or
measurable selection is asserted. -/
def Gap6 : Prop :=
  ∀ (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric), ST2.IsCriticalDG ξ D →
    ∀ (Ω : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω]
      (x : I01.OrdinaryExtractions Ω) (v : S18.Witness I01.prototypeChart.1), v.Safe →
      ∀ᵐ ω ∂x.val.law, ∀ γ γ' : C(ℝ,I01.prototypeChart.1),
        S18.ArcGeodesic (x.val.metric ξ D ω) v.W v.p₀ v.p₁
          (v.length (x.val.metric ξ D ω)).toReal γ →
        S18.ArcGeodesic (x.val.metric ξ D ω) v.W v.p₀ v.p₁
          (v.length (x.val.metric ξ D ω)).toReal γ' → γ = γ'

theorem E9_9_actual_plan (hi : I01.OrdinaryExtractionInput)
    (h1 : Gap1) (h2 : Gap2) (h3 : Gap3) : I01.E9_9_actual := by
  intro ξ D hD Ω _ _ x hdiv hpos hfin C η₀ hη₀ hη₀C
  have hhalf : 0 < η₀ / 2 := by positivity
  have hhalf₀ : η₀ / 2 < η₀ := by linarith
  have hhalfC : η₀ / 2 < C := hhalf₀.trans hη₀C
  obtain ⟨T, hT, hsafe, hbound⟩ := h1 ξ D hD Ω x hdiv hpos hfin
    (η₀ / 2) hhalf hhalfC
  obtain ⟨v, hv, hmass⟩ := positive_test x.val.law T hT
    (fun v => v.event (x.val.passage ξ.val 0) (x.val.metric ξ D) C (η₀ / 2)) _
    hbound (not_upper_below x.val ξ D hfin hhalf hhalfC)
  obtain ⟨hm, hr, hl⟩ := extraction_readers hi hD x
  haveI : IsProbabilityMeasure x.val.law := x.property.1.2.1
  have hh : Measurable x.val.height := x.property.1.2.2.2.2.1
  have hvread := h2 Ω I01.prototypeChart.1 _ x.val.law inferInstance
    (x.val.passage ξ.val 0) (x.val.metric ξ D) v hr hm hl (hsafe v hv).1 (hsafe v hv).2
  obtain ⟨k, hk, hkpos⟩ := positive_slab x.val hh (hvread.event_null C (η₀ / 2)) hmass
  have hvslab := hvread.mono_ac (slab_ac x.val hh k)
  obtain ⟨η, A, A₁, s₀, hgood⟩ := h3 Ω I01.prototypeChart.1 _
    (I01.ordinarySlabLaw x.val k) hk (x.val.passage ξ.val 0) (x.val.metric ξ D) v
    C (η₀ / 2) η₀ (hsafe v hv).1 hvslab hhalf hhalf₀ hη₀C hkpos
  apply witness_choice_spec
  exact ⟨(η, {v with A := A, A₁ := A₁, s₀ := s₀}, k), hgood.to_spec hk⟩

theorem U9_5a_actual_plan (hi : I01.OrdinaryExtractionInput)
    (h4 : Gap4) (h5 : Gap5) (h6 : Gap6) : I01.U9_5a_actual := by
  intro ξ D hD Ω _ _ x v hv C η _ _
  obtain ⟨hm, _, hl⟩ := extraction_readers hi hD x
  have hg := h5 Ω I01.prototypeChart.1 x.val.law x.property.1.2.1
    (x.val.metric ξ D) v hm hl hv
  have hu := h6 ξ D hD Ω x v hv
  have he : ∀ᵐ ω ∂x.val.law,
      ω ∈ v.event (x.val.passage ξ.val 0) (x.val.metric ξ D) C η →
      ∃ γ, ProtectedArc v (x.val.metric ξ D ω) γ := by
    filter_upwards [hl] with ω hω
    intro hE
    exact h4 _ _ v hω hv hE.1 hE.2.1 hE.2.2.1 hE.2.2.2.1
  have hex : ∃ γ, I01.OrdinaryGeodesicSpec x.val ξ D v C η γ :=
    select_geodesics x.val.law (x.val.metric ξ D) v
      (v.event (x.val.passage ξ.val 0) (x.val.metric ξ D) C η) hg hu he
  have hchosen := geodesic_choice_spec x.val ξ D v C η hex
  refine ⟨hchosen, ?_⟩
  filter_upwards [hu, hchosen.2] with ω hω hγ
  exact fun hE γ hArc => hω γ _ hArc (hγ hE).1

end CriticalFK.P522
