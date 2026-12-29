import CriticalFK.P1252Code
import CriticalFK.P1252Core

/-! P1252: the boundary trace of the joint mean from the two records, for one sample space.
The record of the other side belongs to a law `P₀` which dominates `P`. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory Metric IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1252
open S10 P205 P801 P1188

theorem trace_core {Ω : Type} {ℛ 𝒪 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    [StandardBorelSpace Ω] [Nonempty Ω] {P P₀ : Measure Ω} [IsFiniteMeasure P]
    [IsFiniteMeasure P₀] (hac : P ≪ P₀) {G : Set Ω} {W₁ W₂ : Ω → S10.Wall} {s s₂ : Side}
    {K K' g g' : Ω → PlaneField} {n : Ω → ℤ} {v : Ω → ℂ → ℝ}
    (h1 : Measurable[ℛ] W₁) (h2 : Measurable[ℛ] W₂) (h2' : Measurable[𝒪] W₂)
    (hn : Measurable n)
    (hr : FullRecordOn ℛ P ⊤ G K g fun ω => sideWindow (W₁ ω) s ⊓ sideWindow (W₂ ω) s₂)
    (hr' : FullRecordOn 𝒪 P₀ ⊤ G K' g' fun ω => sideWindow (W₂ ω) s₂)
    (hv1 : ∀ᵐ ω ∂P, (W₁ ω).Valid)
    (h0 : ∀ᵐ ω ∂P₀, ω ∈ G → (W₂ ω).Valid ∧ ∀ φ : PlaneTest,
      tsupport φ ⊆ points (sideWindow (W₂ ω) s₂) → g' ω φ = (W₂ ω).datum s₂ * mass φ)
    (hlift : ∀ᵐ ω ∂P, K ω = shift (K' ω) ((n ω : ℝ) * commonPeriod))
    (hmean : ∀ᵐ ω ∂P, ω ∈ G →
      Harmonic (points (sideWindow (W₁ ω) s ⊓ sideWindow (W₂ ω) s₂)) (v ω) ∧
      ∀ φ : PlaneTest, tsupport φ ⊆ points (sideWindow (W₁ ω) s ⊓ sideWindow (W₂ ω) s₂) →
        g ω φ = ∫ z, v ω z * φ z)
    (hbd : ∀ᵐ ω ∂P, ω ∈ G → ∃ C : ℝ,
      ∀ z ∈ points (sideWindow (W₁ ω) s ⊓ sideWindow (W₂ ω) s₂), |v ω z| ≤ C) :
    ∀ᵐ ω ∂P, ω ∈ G → P1081.PhysicalBoundaryTrace ⊤ (g ω) ((W₂ ω).side s₂) ((W₁ ω).side s)
      ((W₂ ω).datum s₂ + (n ω : ℝ) * commonPeriod) := by
  have hG : MeasurableSet G := hr.le _ hr.success
  have hac' : P.restrict G ≪ P₀.restrict G := hac.restrict G
  have m1 : Measurable W₁ := h1.mono hr.le le_rfl
  have m2 : Measurable W₂ := h2.mono hr.le le_rfl
  have mg : Measurable g := hr.gm.mono hr.le le_rfl
  have mg' : Measurable g' := hr'.gm.mono hr'.le le_rfl
  have sub : ∀ {A B : Ω → PlaneField}, Measurable A → Measurable B →
      Measurable fun ω => A ω - B ω := fun hA hB =>
    LQGMetric.measurable_distOn_iff.2 fun φ => ((LQGMetric.measurable_distOn_apply φ).comp hA).sub
      ((LQGMetric.measurable_distOn_apply φ).comp hB)
  have g0 := (ae_restrict_iff' hG).2 h0
  -- what is known at one sample
  have facts : ∀ᵐ ω ∂P.restrict G, (W₁ ω).Valid ∧ (W₂ ω).Valid ∧
      (∀ φ : PlaneTest, tsupport φ ⊆ points (sideWindow (W₂ ω) s₂) →
        g' ω φ = (W₂ ω).datum s₂ * mass φ) ∧
      K ω = shift (K' ω) ((n ω : ℝ) * commonPeriod) ∧
      (Harmonic (points (sideWindow (W₁ ω) s ⊓ sideWindow (W₂ ω) s₂)) (v ω) ∧
        ∀ φ : PlaneTest, tsupport φ ⊆ points (sideWindow (W₁ ω) s ⊓ sideWindow (W₂ ω) s₂) →
          g ω φ = ∫ z, v ω z * φ z) ∧
      ∃ C : ℝ, ∀ z ∈ points (sideWindow (W₁ ω) s ⊓ sideWindow (W₂ ω) s₂), |v ω z| ≤ C := by
    filter_upwards [ae_restrict_of_ae hv1, hac'.ae_le g0, ae_restrict_of_ae hlift,
      (ae_restrict_iff' hG).2 hmean, (ae_restrict_iff' hG).2 hbd] with ω a b c d e
    exact ⟨a, b.1, b.2, c, d, e⟩
  have geo : ∀ ω, (∀ z ∈ points (sideWindow (W₁ ω) s ⊓ sideWindow (W₂ ω) s₂),
        pt z ∈ (W₂ ω).side s₂) ∧
      (∀ z, pt z ∈ (W₁ ω).side s → pt z ∈ (W₂ ω).side s₂ →
        z ∈ points (sideWindow (W₁ ω) s ⊓ sideWindow (W₂ ω) s₂)) := fun ω =>
    ⟨fun z hz => (P206.points_side (W₂ ω) s₂).subset hz.2, fun z a b =>
      ⟨(P206.points_side (W₁ ω) s).symm.subset a, (P206.points_side (W₂ ω) s₂).symm.subset b⟩⟩
  have val : ∀ ω, (Harmonic (points (sideWindow (W₁ ω) s ⊓ sideWindow (W₂ ω) s₂)) (v ω) ∧
        ∀ φ : PlaneTest, tsupport φ ⊆ points (sideWindow (W₁ ω) s ⊓ sideWindow (W₂ ω) s₂) →
          g ω φ = ∫ z, v ω z * φ z) →
      ContinuousOn (v ω) (points (sideWindow (W₁ ω) s ⊓ sideWindow (W₂ ω) s₂)) ∧
      ∀ z ∈ points (sideWindow (W₁ ω) s ⊓ sideWindow (W₂ ω) s₂),
        P1187.value (g ω) z = v ω z := fun ω h =>
    ⟨fun z hz => (h.1 z hz).1.continuousAt.continuousWithinAt,
      fun z hz => P1187.value_eq le_top h.1 h.2 hz⟩
  have tr : ∀ ω, IsClosed (W₂ ω).loop.trace ∧ (W₂ ω).loop.trace.Nonempty := fun ω =>
    ⟨P170.trace_isClosed _, P170.trace_nonempty _⟩
  -- the measurable conclusion
  have hC : MeasurableSet {ω | Code (sideWindow (W₁ ω) s)
      (sideWindow (W₁ ω) s ⊓ sideWindow (W₂ ω) s₂) (W₂ ω).loop.trace (g ω)
      ((W₂ ω).datum s₂ + (n ω : ℝ) * commonPeriod)} :=
    code_measurable ((P206.measurable_sideWindow s).comp m1)
      ((measurable_inf_side s s₂).comp (m2.prodMk m1)) m2 mg
      (((P206.measurable_datum s₂).comp m2).add
        (((measurable_from_top (f := fun k : ℤ => (k : ℝ))).comp hn).mul_const _))
  have hq := both_quiet hac' m1 m2 (s := s) (s₂ := s₂) (sub hr.hm mg) (sub hr'.hm mg')
    (g0.mono fun ω h => h.1)
    (fun B hB φ => residual_chars hr (Eventually.mono (hac.ae_le h0) fun ω h hω =>
      InteractingSLE.GFF.zbAdmissible_mono inf_le_right (P206.side_admissible (h hω).1 s₂))
      ((h2.prodMk h1) hB) φ)
    (fun B hB φ => residual_chars hr' (h0.mono fun ω h hω => P206.side_admissible (h hω).1 s₂)
      (h2' hB) φ)
  have hcode := ae_of_fibres m2 hC (by
    let := P206.wall_standardBorel
    filter_upwards [hq, Lib.N27_4.ae_ae_condDistrib_id m2.aemeasurable facts,
      Lib.N27_4.ae_condDistrib_id_eq (P := P.restrict G) m2 (g := id) measurable_id
        Function.injective_id] with y a b c
    filter_upwards [a, b, c] with ω ⟨q1, q2⟩ ⟨f1, f2, f3, f4, f5, C, f6⟩ hy
    rw [← hy] at q1 q2
    obtain ⟨c1, c2⟩ := val ω f5
    refine code_of_values (tr ω).1 (tr ω).2 c1 c2 fun z hz hzK => ?_
    obtain ⟨hf, hi⟩ := sideChart_spec f2 s₂
    refine point_value hf hi (P209.sides f1 s).openA
      (sideWindow (W₁ ω) s ⊓ sideWindow (W₂ ω) s₂).isOpen (geo ω).1 (geo ω).2 f5.1 f6 f5.2
      (fun b χ hχ => reads_of_quiet f2 f4 f3 q1 q2 b hχ) ?_
      ((P206.points_side (W₁ ω) s).subset hz)
    rw [(P209.sides f2 s₂).frontierA]
    exact hzK)
  refine (ae_restrict_iff' hG).1 ?_
  filter_upwards [hcode, facts] with ω hω ⟨f1, f2, f3, f4, f5, C, f6⟩
  obtain ⟨c1, c2⟩ := val ω f5
  refine trace_of_values (P209.sides f1 s).openA
    (sideWindow (W₁ ω) s ⊓ sideWindow (W₂ ω) s₂).isOpen (geo ω).2 f5.1 f6 f5.2
    fun z hz hzQ => ?_
  rw [(P209.sides f2 s₂).frontierA] at hz
  exact values_of_code (tr ω).1 (tr ω).2 c1 c2 hω ((P206.points_side (W₁ ω) s).symm.subset hzQ) hz

end CriticalFK.P1252
