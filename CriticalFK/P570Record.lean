import CriticalFK.P570LowerValues
import CriticalFK.P368Upper
import CriticalFK.P705State
import CriticalFK.P705Law
import CriticalFK.P705Values
import CriticalFK.P546Chart

/-! P570: the record (area, height, limits of the tested costs) of an ordinary extraction. Its law only depends on
the finite laws, and the comparison events are null measurable functions of it. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P570
open I01

/-- Area of the limit state, limiting mass, limits of the tested costs. -/
abbrev Rec := ST2.SphereProbability × ℝ × (ℕ → ℕ → ℝ≥0∞)

instance area_polish : PolishSpace ST2.SphereProbability := by
  let : MetricSpace ST2.SphereProbability := TopologicalSpace.metrizableSpaceMetric _
  infer_instance

variable {Ω : Type} [MeasurableSpace Ω]

def record (x : OrdinaryData Ω) (ξ : ℝ) (ω : Ω) : Rec :=
  ((x.state ω).2, Real.exp (2 * x.height ω),
    fun q k => liminf (fun j => (x.observations ξ 0 ω).value j q k) atTop)

/-- The j-th reading of a finite map. -/
def reading (P t : ℝ) (z : PalmSample) : Rec :=
  (areaRead z, pairAreaUnit P * (2 * (z.1 + 1) : ℝ), fun q k => P705.palmValue t z q k)

theorem reading_measurable (P t : ℝ) : Measurable (reading P t) := by
  refine areaRead_measurable.prodMk (Measurable.prodMk ?_
    (Measurable.of_eval fun q => Measurable.of_eval fun k => P705.palmValue_measurable t q k))
  have h : Measurable fun z : PalmSample => z.1 := P519.palm_measurable (f := fun y => y.1) fun _ => measurable_const
  exact (measurable_from_top (f := fun n : ℕ => pairAreaUnit P * (2 * (n + 1) : ℝ))).comp h

theorem reading_limit {x : OrdinaryData Ω} (hx : IsOrdinaryExtraction x) (ξ : ℝ) :
    ∀ᵐ ω ∂x.law, Tendsto (fun j => reading (x.perimeter 0 j) (x.unit j * S18.weight ξ 0) (x.finite 0 j ω)) atTop
      (𝓝 (record x ξ ω)) := by
  obtain ⟨-, -, -, -, -, -, -, -, h1, -, h2⟩ := hx
  filter_upwards [h1, h2 ξ] with ω h1 h2
  exact (area_limit (h1 0).2.2).prodMk_nhds ((h1 0).2.1.prodMk_nhds
    (tendsto_pi_nhds.2 fun q => tendsto_pi_nhds.2 fun k => h2 0 q k))

/-- An extraction and any extraction along a subsequence of it have the same law of the record. -/
theorem record_law {Ω' : Type} [MeasurableSpace Ω'] {x : OrdinaryData Ω} {y : OrdinaryData Ω'}
    (hx : IsOrdinaryExtraction x) (hy : IsOrdinaryExtraction y) {r : ℕ → ℕ} (hr : StrictMono r)
    (hi : y.index = x.index ∘ r) (hu : y.unit = x.unit ∘ r) (ξ : ℝ) :
    AEMeasurable (record x ξ) x.law ∧ AEMeasurable (record y ξ) y.law ∧
      x.law.map (record x ξ) = y.law.map (record y ξ) := by
  have := hx.2.1
  have := hy.2.1
  have hP (j : ℕ) : y.perimeter 0 j = x.perimeter 0 (r j) := by simp [OrdinaryData.perimeter, hi]
  have hU (j : ℕ) : y.unit j = x.unit (r j) := by simp [hu]
  have hfx := fun j => hx.2.2.2.2.2.2.2.1 0 (r j)
  have hfy := fun j => hy.2.2.2.2.2.2.2.1 0 j
  have h := P705.conditioned_limit (P := x.law) (Q := y.law) (u := fun j => x.finite 0 (r j))
    (v := fun j => y.finite 0 j) (fun j => (hfx j).1) (fun j => (hfy j).1) MeasurableSet.univ (c := fun _ => 1)
    (fun j => by rw [(hfx j).2, (hfy j).2, hP, Measure.restrict_univ, one_smul])
    (read := fun j => reading (y.perimeter 0 j) (y.unit j * S18.weight ξ 0)) (fun j => reading_measurable _ _)
    (X := record x ξ) (Y := record y ξ)
    (by
      filter_upwards [reading_limit hx ξ] with ω hω
      simp only [hP, hU]
      exact hω.comp hr.tendsto_atTop)
    (reading_limit hy ξ) (H := univ) (Eventually.of_forall fun b => Eventually.of_forall fun j => by simp) (by simp)
  simpa using h

/-! ### The comparison events in terms of the record -/

/-- The metric which a record shows, by a reader of the state from its area. -/
def recMetric (ρ : ST2.SphereProbability → ST2.State) (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric) (z : Rec) :
    P02.Distance prototypeChart.1 :=
  S02.localMetric ξ D prototypeChart.1 (restrictField prototypeChart.1
    (shift (ST2.localField 2 (ρ z.1).1) (Real.log z.2.1 / 2)))

theorem recMetric_measurable {ρ : ST2.SphereProbability → ST2.State} (hρ : Measurable ρ) {ξ : Ioi (0 : ℝ)}
    {D : ST2.DGMetric} (hD : ST2.IsCriticalDG ξ D) : Measurable (recMetric ρ ξ D) := by
  have h1 : Measurable fun z : Rec => (ρ z.1).1 := continuous_fst.measurable.comp (hρ.comp measurable_fst)
  exact ((P02.L2_10_of.2 ξ D hD).1.measurable _).comp ((Lib.N2_3R.measurable_restrictField le_top).comp
    (P02.measurable_shift.comp (((P11.measurable_localField 2).comp h1).prodMk
      ((Real.measurable_log.comp measurable_snd.fst).div_const 2))))

theorem record_metric {x : OrdinaryData Ω} (hx : IsOrdinaryExtraction x) {ρ : ST2.SphereProbability → ST2.State}
    (hρ : ∀ᵐ s ∂(ST2.Pcrit : Measure ST2.State), ρ s.2 = s) (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric) :
    ∀ᵐ ω ∂x.law, recMetric ρ ξ D (record x ξ ω) = x.metric ξ D ω := by
  filter_upwards [P546.state_ae hx hρ] with ω hω
  simp only [recMetric, record, hω, Real.log_exp, mul_div_cancel_left₀ _ (two_ne_zero' ℝ)]
  rfl

theorem upper_record {x : OrdinaryData Ω} (hx : IsOrdinaryExtraction x) {ρ : ST2.SphereProbability → ST2.State}
    (hρ : ∀ᵐ s ∂(ST2.Pcrit : Measure ST2.State), ρ s.2 = s) (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric) (C : ℝ≥0) :
    ∀ᵐ ω ∂x.law, S17.UpperAt (x.passage ξ.val 0) (x.metric ξ D ω) C ω ↔
      record x ξ ω ∈ {z : Rec | UpperValues prototypeChart (recMetric ρ ξ D z) C z.2.2} := by
  obtain ⟨-, -, hu, -, -, -, -, -, h1, -, h2⟩ := id hx
  filter_upwards [h1, h2 ξ, record_metric hx hρ ξ D] with ω h1 h2 h3
  rw [← h3]
  exact upperAt_iff hu (h1 0).2.2 (fun q k => h2 0 q k) _ C

theorem lower_record {x : OrdinaryData Ω} (hx : IsOrdinaryExtraction x) {ρ : ST2.SphereProbability → ST2.State}
    (hρ : ∀ᵐ s ∂(ST2.Pcrit : Measure ST2.State), ρ s.2 = s) (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric) (c : ℝ≥0) :
    ∀ᵐ ω ∂x.law, S17.LowerAt (x.passage ξ.val 0) (x.metric ξ D ω) c ω ↔
      record x ξ ω ∈ {z : Rec | LowerValues prototypeChart (recMetric ρ ξ D z) c z.2.2} := by
  obtain ⟨-, -, hu, -, -, -, -, -, h1, -, h2⟩ := id hx
  filter_upwards [h1, h2 ξ, record_metric hx hρ ξ D] with ω h1 h2 h3
  rw [← h3]
  exact lowerAt_iff hu (h1 0).2.2 (fun q k => h2 0 q k) _ c

theorem value_measurable (q k : ℕ) : Measurable fun z : Rec => z.2.2 q k :=
  (measurable_pi_apply k).comp ((measurable_pi_apply q).comp measurable_snd.snd)

theorem lower_measurable {M : Rec → P02.Distance prototypeChart.1} (hM : Measurable M) (c : ℝ≥0) :
    MeasurableSet {z : Rec | LowerValues prototypeChart (M z) c z.2.2} := by
  simp only [LowerValues, ofPred_forall]
  refine .iInter fun c₀ => .iInter fun c₁ => .iInter fun D => .iInter fun k => .iInter fun a =>
    .iInter fun _ => MeasurableSet.imp (p := fun z : Rec => ∀ x y : prototypeChart.1,
      P502.chartEmbedding prototypeChart x ∈ region c₀ (slack k) →
      P502.chartEmbedding prototypeChart y ∈ region c₁ (slack k) → ENNReal.ofReal a ≤ (c : ℝ≥0∞) * M z (x, y)) ?_
      (measurableSet_le measurable_const (value_measurable _ _))
  have h : IsClosed {d : P02.Distance prototypeChart.1 | ∀ x y : prototypeChart.1,
      P502.chartEmbedding prototypeChart x ∈ region c₀ (slack k) →
      P502.chartEmbedding prototypeChart y ∈ region c₁ (slack k) → ENNReal.ofReal a ≤ (c : ℝ≥0∞) * d (x, y)} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun x => isClosed_iInter fun y => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_le continuous_const ((ENNReal.continuous_const_mul ENNReal.coe_ne_top).comp (continuous_eval_const _))
  exact hM h.measurableSet

/-- Curves of the chart which pass a test. -/
theorem accepted_open (q k : ℕ) :
    IsOpen {γ : C(unitInterval, prototypeChart.1) | (tests q k).Accepts (read prototypeChart γ)} := by
  obtain ⟨h1, h2, h3⟩ := P502.tests_open q k
  let e : C(prototypeChart.1, ST1.Sphere) := ⟨_, (P502.chartEmbedding_open prototypeChart).continuous⟩
  let p : C(ℝ, unitInterval) := ⟨projIcc 0 1 zero_le_one, continuous_projIcc⟩
  have hc : Continuous fun γ : C(unitInterval, prototypeChart.1) => e.comp (γ.comp p) :=
    (ContinuousMap.continuous_postcomp e).comp (ContinuousMap.continuous_precomp p)
  exact (P502.accepts_open (tests q k) h1 h2 h3).preimage hc

theorem upper_null {M : Rec → P02.Distance prototypeChart.1} (hM : Measurable M) (C : ℝ≥0) (μ : Measure Rec)
    [IsFiniteMeasure μ] : NullMeasurableSet {z : Rec | UpperValues prototypeChart (M z) C z.2.2} μ := by
  let R : Set ℕ := {q | ∃ m A B D, visitTest m A B D = q}
  let Bad (q k : ℕ) : Set (Rec × C(unitInterval, prototypeChart.1)) :=
    {z | (z.2 ∈ {γ : C(unitInterval, prototypeChart.1) | ∃ s t, γ s ≠ γ t}) ∧
      P02.curveLength (M z.1) z.2 < ∞ ∧
      (z.2 ∈ {γ : C(unitInterval, prototypeChart.1) | (tests q k).Accepts (read prototypeChart γ)}) ∧
      (C : ℝ≥0∞) * P02.curveLength (M z.1) z.2 < z.1.2.2 q k}
  have he : {z : Rec | UpperValues prototypeChart (M z) C z.2.2} =
      ⋂ (q : ℕ) (_ : q ∈ R) (k : ℕ), (Prod.fst '' Bad q k)ᶜ := by
    ext z
    simp only [mem_iInter, mem_compl_iff]
    constructor
    · rintro h _ ⟨m, A, B, D, rfl⟩ k ⟨⟨z', γ⟩, ⟨h1, h2, h3, h4⟩, rfl⟩
      exact absurd (h m A B D k γ h1 h2 h3) (not_le.2 h4)
    · intro h m A B D k γ h1 h2 h3
      by_contra h4
      exact h _ ⟨m, A, B, D, rfl⟩ k ⟨(z, γ), ⟨h1, h2, h3, not_le.1 h4⟩, rfl⟩
  rw [he]
  refine .iInter fun q => .iInter fun _ => .iInter fun k => (P368.null_projection μ ?_).compl
  have hlen := P368.measurable_sampleLength hM
  exact (P368.measurableSet_second P368.isOpen_nonconstant).inter ((measurableSet_lt hlen measurable_const).inter
    ((P368.measurableSet_second (accepted_open q k)).inter
      (measurableSet_lt (hlen.const_mul _) ((value_measurable q k).comp measurable_fst))))

end CriticalFK.P570
