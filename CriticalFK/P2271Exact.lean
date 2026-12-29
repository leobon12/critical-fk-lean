import CriticalFK.P2271Contact
import CriticalFK.P2082
import CriticalFK.P472SeamE
import CriticalFK.P463Close

/-! P2271, part 2: almost every critical cut, and so every branch of an exploration, has the properties `Exact` of part 1 (`exact_run`, `exact_ae`); the labels of a loop which is cut off run over the whole circle. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2271
open S07
open I01 (inputLaw)

/-- The trunk and the children lie in the closed disk, and every point of the rim of a child has a label. -/
def Labelled (b : CriticalBranch) : Prop := (∀ t, b.exploration.geometry.trunk t ∈ Metric.closedBall (0 : ℂ) 1) ∧ ∀ i c, b.exploration.offspring i = some c →
  ContinuousOn c.chart (Metric.closedBall 0 1) ∧ c.chart '' Metric.closedBall (0 : ℂ) 1 ⊆ Metric.closedBall 0 1 ∧ c.chart '' Metric.sphere (0 : ℂ) 1 ⊆ c.image '' Icc 0 c.perimeter

theorem exact_run (H : P1860.CutInputs) (hw : S44.Q17_law) {σ : Measure (ℝ × ℝ)} (hσ : S44.SplitLaw σ) : ∀ᵐ p ∂S44.cutMix σ, Exact (cutReadout 2 p) ∧ Labelled (cutReadout 2 p) := by
  have h1 := P474.critMap_exists_of H.h53'
  have hl := P460.Q13_loops_of P201.U6_1a_new
  have hm := P460.Q13_meet_of P201.U6_1a_new
  filter_upwards [P472.ae_full4 h1 P460.Q13_trunk_of hl hm H.dense H.clock (P463.CriticalReadout_measurable_of h1) hw hσ, P472.Q16_source_of h1 P460.Q13_trunk_of hl hm H.dense H.clock σ hσ, H.mixed σ hσ, H.clock σ hσ] with p ⟨h, g₀, e, E⟩ hs a c
  have e1 : cutReadout 2 p = cutReadout 2 (p.1, g₀) := P472.same_run e
  have S := E.env.smp
  rw [e1] at hs a c ⊢
  have child : ∀ i ch, (cutReadout 2 (p.1, g₀)).exploration.offspring i = some ch → (cutReadout 2 (p.1, g₀)).exploration.geometry.trunk ch.time = ch.image 0 ∧
      ContinuousOn ch.chart (Metric.closedBall 0 1) ∧ ch.chart '' Metric.closedBall (0 : ℂ) 1 ⊆ Metric.closedBall 0 1 ∧ ch.chart '' Metric.sphere (0 : ℂ) 1 ⊆ ch.image '' Icc 0 ch.perimeter := fun i ch hc => by
    have hC := P147.child_chart S.marks S.crit.gen.tame S.crit.gen.full0 hc
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 (show (S05.rawCut 2 p.1 g₀ i).map (S05.pinchChild 2 p.1 g₀) = some ch from hc)
    have hb := S.back_at hx
    obtain ⟨-, -, h3, h4⟩ := P112.pinch_run S.marks S.crit.gen.tame S.crit.gen.full0 hx
    have hK := E.env.child i x hx
    refine ⟨?_, hC.cont, (P149.offspring_inside_parent hc ⟨hC.cont, hC.diff, hC.bij.injOn⟩).2, ?_⟩
    · have e : (cutReadout 2 (p.1, g₀)).exploration.geometry.trunk (S05.pinchChild 2 p.1 g₀ x).time = x.root := by
        show S05.parentTrace p.1 g₀ (S05.completeAt 2 p.1 g₀ (S05.quantumClock 2 p.1 g₀ x.time).toNNReal) = _
        rw [hb]
        obtain ⟨-, -, rfl⟩ := P100.raw_iff.1 hx; rfl
      rw [e, ← h4]
      change x.chart _ = x.chart (S04.boundaryLabel _ (S05.incomingPrime p.1 g₀ x) ((if x.side != x.positive then (0 : ℝ) else -0) / x.perimeter))
      simp [P149.boundaryLabel_zero]
    · rintro _ ⟨z, hz, rfl⟩
      have := (P157.label_onto (b := x.side != x.positive) hK.per hK.circle h3).ge hz
      obtain ⟨q, q1, q2⟩ := this
      exact ⟨q, q1, congrArg x.chart q2⟩
  refine ⟨⟨c.1, a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2.1, fun i ch hc => (child i ch hc).1, ?_⟩, fun t => mem_closedBall_zero_iff.2 (P229.trace_ball S.marks S.crit.gen _), fun i ch hc => (child i ch hc).2⟩
  rw [hs]
  exact ⟨_, mem_sphere_zero_iff_norm.2 S.marks.1, rfl⟩

/-- Every branch of an exploration has the properties. -/
theorem exact_ae {Λ : Measure K13.Input} [IsProbabilityMeasure Λ] {q : ProbabilityTheory.Kernel K13.Input K13.Data} (H : P1860.CutInputs) (hw : S44.Q17_law) (hq : K13.IsExploration q Λ) :
    ∀ᵐ r ∂(Λ ⊗ₘ q), ∀ n g, K13.Met r.2.1 n → Exact (K13.branchOf r.2.1 n g) ∧ Labelled (K13.branchOf r.2.1 n g) := by
  refine ae_all_iff.2 fun n => ae_all_iff.2 fun g => ?_
  obtain ⟨Y, -, hY⟩ := P1863.exists_version hq n g (p := fun c => Exact (cutReadout 2 c) ∧ Labelled (cutReadout 2 c)) fun ρ _ hρ => P475.ae_mixed hρ fun σ hσ => exact_run H hw hσ
  exact hY.mono fun r h m => (h m).2

/-- All branches of the exploration of one sample. -/
def Sharp (D : K13.Data) : Prop := ∀ n g, K13.Met D.1 n → Exact (K13.branchOf D.1 n g) ∧ Labelled (K13.branchOf D.1 n g)

/-- `P2082.good_ae`, with these properties. -/
theorem good_ae (H : P1860.CutInputs) (hw : S44.Q17_law) (hT : S02.T1_1) (hC : S02.CLE4SphereLaw) (h9 : S08.P5_9) (h6 : S10.P6_1) (hs : S43.U6_1a_signs) (h1 : S48.TreeExists) (h3 : S48.FanTheorem)
    {Ω : Type} [MeasurableSpace Ω] {x : I01.RawSurfaceData Ω} {κ : I01.SurfaceKind} (hx : I01.IsSurface κ x) (he : K13.HasExploration (inputLaw x)) :
    ∀ᵐ ω ∂x.primary.law, ∃ D V, P2082.Good (I01.surfaceInput x ω,D) V ∧ Sharp D := by
  obtain ⟨q, hq⟩ := he
  have := hq.markov
  have hS := P589.SurfaceInputMeasurable_of κ Ω x hx
  have := K13.surface_finite hx
  have hl := P460.Q13_loops_of P201.U6_1a_new
  have hm := P460.Q13_meet_of P201.U6_1a_new
  have hsrc : ∀ᵐ r ∂(inputLaw x ⊗ₘ q), ∀ n g, K13.Met r.2.1 n → (K13.branchOf r.2.1 n g).exploration.geometry.trunk 0 = K13.source r.2.1 n := ae_all_iff.2 fun n => ae_all_iff.2 fun g => by
    obtain ⟨Y, -, hY⟩ := P1863.exists_version hq n g (p := fun c => (S07.cutReadout 2 c).exploration.geometry.trunk 0 = c.1.1.2) fun ρ _ hρ =>
      P475.ae_mixed hρ fun σ hσ => P472.Q16_source_of (P474.critMap_exists_of H.h53') P460.Q13_trunk_of hl hm H.dense H.clock σ hσ
    exact hY.mono fun r h m => (h m).2
  have h := (P1992.sound_ae hT hC h9 h6 hs h1 h3 H.h53' hl hm H.dense H.clock hx hq).and (hsrc.and (hq.shown.and ((P1860.nice_ae H hq).and (exact_ae H hw hq))))
  have h' := Measure.ae_ae_of_ae_compProd (μ := inputLaw x) h
  have h2 := ae_of_ae_map hS.2 h'
  filter_upwards [h2, P2036.facts_sample h1 h3 hx] with ω a b
  obtain ⟨D, ⟨a1, a2⟩, a3, a4, a5, a6⟩ := a.exists
  obtain ⟨V, hV⟩ := P2067.toured a4 a5
  exact ⟨D, V, ⟨b, hV, a1, a3, a2⟩, a6⟩

end CriticalFK.P2271
