import CriticalFK.P569Pointwise
import CriticalFK.P570Transport

/-! P569: almost every output of a recipe is a change in the sense of `Change`. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P569
open I01

variable {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] {x : OrdinaryData Ω} {ξ : Ioi (0:ℝ)}
  {D : ST2.DGMetric} {y : ShellSystem Ω} {C' : ℝ}

omit [StandardBorelSpace Ω] in
/-- What is almost sure for the law is almost sure for the outputs of a successful shell. -/
theorem output_ae (hy : y.Valid x ξ D C') (c : S15.GridCode) (b : Fin (y.count + 1))
    {p : OrdinaryProposalSample Ω → Prop} (h : ∀ᵐ ω ∂ordinaryProposalLaw x, p ω) :
    ∀ᵐ ω ∂(ordinaryProposalLaw x).restrict (y.success x c), ∀ᵐ ω' ∂y.transport c b ω, p ω' := by
  obtain ⟨-, ⟨-, h1, h2⟩, -, h3, -⟩ := hy
  exact (h1.restrict _).ae_le (P570.ae_of_bind_le ((h3 c).2 b).2.1 (h2.ae_le h))

/-- `supportedPair` keeps the lower profiles of all tests with bounded support outside of the enlarged disk (K48). -/
theorem same_lower {s : S15.Shell} (hr : 0 < s.radius) {ξ : ℝ} {ω ω' : OrdinaryFieldSample Ω}
    (h : supportedPair x ξ s ω' = supportedPair x ξ s ω) :
    ∀ L, SameLower x ξ ((Metric.closedBall s.center (4 * s.radius))ᶜ ∩ Metric.ball 0 L) ω.1 ω'.1 := by
  intro L q hq'
  have hq := hq'.trans inter_subset_left
  have hb : Bornology.IsBounded (testSupport q) := Metric.isBounded_ball.subset (hq'.trans inter_subset_right)
  have h1 := congrFun (congrArg (fun z => z.2.2.1) h) q
  have hV : testSupport q ⊆ (fun z : ℂ => s.center + s.radius * z) '' (exteriorWindow shellGeometry : Set ℂ) := by
    refine hq.trans fun w hw => ⟨(w - s.center) / s.radius, ?_, ?_⟩
    · change (w - s.center) / s.radius ∉ Metric.closedBall (0:ℂ) shellGeometry.enlargement
      rw [mem_closedBall_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le, not_le, lt_div_iff₀ hr,
        ← dist_eq_norm]
      have h2 : 4 * s.radius < dist w s.center := not_le.1 fun h3 => hw (Metric.mem_closedBall.2 h3)
      have h4 : (shellGeometry.enlargement : ℝ) = 4 := by norm_num [shellGeometry]
      rwa [h4]
    · have : (s.radius : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
      field_simp; ring
  change (x.observations ξ 0 ω'.1).lowerProfile (compactCoordinate _ q) =
    (x.observations ξ 0 ω.1).lowerProfile (compactCoordinate _ q) at h1
  rwa [compactCoordinate_exact _ q hV hb] at h1

theorem change_ae (hx : IsOrdinaryExtraction x) (hD : ST2.IsCriticalDG ξ D) (hy : y.Valid x ξ D C') {C : ℝ≥0}
    (hC : S17.Upper x.law (x.passage ξ.val 0) (x.metric ξ D) C) {M : ℝ}
    (hM : ∀ a s z, |(y.recipe a).placed s z| ≤ M) (c : S15.GridCode) (b : Fin (y.count + 1))
    (hr : 0 < (actualShell c).radius) :
    ∀ᵐ ω ∂(ordinaryProposalLaw x).restrict (y.success x c), ∀ᵐ ω' ∂y.transport c b ω,
      Change x ξ D C M (actualShell c) ω.1.1 ω'.1.1 := by
  have hrec := hy.2.2.1 b
  have hf : ContDiff ℝ (⊤ : ℕ∞) ((y.recipe b).placed (actualShell c)) := placed_smooth hrec _
  have h9 := P1437.sphere_area_input
  have base := P570.sample_ae hx (((P546.length_metric h9 hx hD).and (area_read h9 hx)).and
    (hx.2.2.2.2.2.2.2.2.1.and ((hx.2.2.2.2.2.2.2.2.2.2 ξ.val).and hC)))
  have w1 := P570.sample_ae hx (metric_change hx hD hf)
  have w2 := P570.sample_ae hx (metric_change hx hD hf.neg)
  have hT := ((hy.2.2.2.1 c).2 b).2.2
  filter_upwards [ae_restrict_of_ae base, ae_restrict_of_ae w1, output_ae hy c b base, output_ae hy c b w2, hT]
    with ω a1 a2 a3 a4 a5
  filter_upwards [a3, a4, a5] with ω' b3 b4 ⟨b5, b6⟩
  have hF : x.field ω'.1.1 = x.field ω.1.1 + regular ⊤ ((y.recipe b).placed (actualShell c)) := congrArg Prod.fst b5
  exact {
    len := a1.1.1
    len' := b3.1.1
    weight := by
      refine ⟨_, hf.continuous, hM b _, placed_zero hrec hr, ?_, ?_, hF⟩
      · have : x.metric ξ D ω'.1.1 = fieldMetric ξ D (x.field ω'.1.1) := rfl
        rw [this, hF]; exact a2
      · have h1 : x.field ω'.1.1 + regular ⊤ (fun z => -(y.recipe b).placed (actualShell c) z) = x.field ω.1.1 := by
          rw [hF]; exact regular_neg_cancel hf.continuous _
        have h2 : x.metric ξ D ω.1.1 = fieldMetric ξ D (x.field ω.1.1) := rfl
        rw [h2, ← h1]; exact b4
    area := a1.1.2
    area' := b3.1.2
    comp := (a1.2.1 0).2.2
    comp' := (b3.2.1 0).2.2
    settled := a1.2.2.1 0
    upper := a1.2.2.2
    low := same_lower hr b6 }

#print axioms change_ae
end CriticalFK.P569
