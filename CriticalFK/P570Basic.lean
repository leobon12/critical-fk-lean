import CriticalFK.I01StatementsActual9
import CriticalFK.P565Proposals
import CriticalFK.P569Visits

/-! Common tools for (9.10), U9.5b and (9.11) on the actual maps: the first two coordinates of the law with
proposals have the ordinary null sets; measurable subsets with the same mass; one record of everything known
about a gap extraction and one tolerance. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P570
open I01

theorem compProd_ae_fst {A B : Type*} [MeasurableSpace A] [MeasurableSpace B] {μ : Measure A} [SFinite μ]
    {κ : Kernel A B} [IsSFiniteKernel κ] {p : A → Prop} (h : ∀ᵐ a ∂μ, p a) : ∀ᵐ z ∂μ ⊗ₘ κ, p z.1 := by
  obtain ⟨s, hs, hm, h0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  have : ∀ᵐ z ∂μ ⊗ₘ κ, z.1 ∈ sᶜ :=
    Measure.ae_compProd_of_ae_fst κ hm.compl (measure_eq_zero_iff_ae_notMem.1 h0)
  exact this.mono fun z hz => by_contra fun hn => hz (hs hn)

variable {Ω : Type} [MeasurableSpace Ω]

/-- A property of the fields that holds almost surely also holds under the law with proposals. -/
theorem field_ae [StandardBorelSpace Ω] {x : OrdinaryData Ω} (hx : IsOrdinaryExtraction x)
    {p : OrdinaryFieldSample Ω → Prop} (h : ∀ᵐ ω ∂ordinaryFieldLaw x, p ω) :
    ∀ᵐ ω ∂ordinaryProposalLaw x, p ω.1 := by
  have : IsProbabilityMeasure x.law := hx.2.1
  have : IsFiniteMeasure (ordinaryFieldLaw x) := P513.fieldLaw_finite x hx.2.2.2.1
  rw [P565.proposalLaw_eq x hx.2.2.2.1 hx.2.2.2.2.1 (P513.OrdinaryGivenFields_of Ω x hx).1]
  exact compProd_ae_fst h

/-- The same for a property of the ordinary sample. -/
theorem sample_ae [StandardBorelSpace Ω] {x : OrdinaryData Ω} (hx : IsOrdinaryExtraction x)
    {p : Ω → Prop} (h : ∀ᵐ ω ∂x.law, p ω) : ∀ᵐ ω ∂ordinaryProposalLaw x, p ω.1.1 := by
  have : IsProbabilityMeasure x.law := hx.2.1
  refine field_ae hx (p := fun ω => p ω.1) ?_
  have : IsSFiniteKernel fieldCompanionKernel := by
    rcases P513.companion_cases with h | h
    · infer_instance
    · rw [h]; infer_instance
  rw [P513.fieldLaw_eq x hx.2.2.2.1]
  exact compProd_ae_fst h

/-- What the earlier statements give for one gap extraction. -/
structure Known (x : OrdinaryData Ω) (ξ : Ioi (0:ℝ)) (D : ST2.DGMetric) (η₀ : ℝ) : Prop where
  ext : IsOrdinaryExtraction x
  prob : IsProbabilityMeasure (ordinaryProposalLaw x)
  valid : (modification x ξ D).1.Valid x ξ D (upperReal x ξ D)
  covers : (modification x ξ D).2.Covers x (modification x ξ D).1
  safe : (visitWitness x ξ D η₀).Safe
  eta_pos : 0 < (visitChoice x ξ D η₀).1
  eta_lt : (visitChoice x ξ D η₀).1 < min η₀ (upperReal x ξ D / 2)
  event_null : NullMeasurableSet (visitEvent x ξ D η₀) (ordinaryProposalLaw x)
  relaxed_null : ∀ e, NullMeasurableSet (relaxedEvent x ξ D η₀ e) (ordinaryProposalLaw x)
  hit_null : ∀ c a, NullMeasurableSet (visitHit x ξ D η₀ c a) (ordinaryProposalLaw x)
  eligible_null : ∀ e c, NullMeasurableSet (visitEligible x ξ D η₀ e c) (ordinaryProposalLaw x)
  pos : 0 < ordinaryProposalLaw x (visitFamily x ξ D η₀).event
  errors : VisitErrorSpec x ξ D η₀ (visitErrors x ξ D η₀)
  geod : ∀ᵐ ω ∂ordinaryProposalLaw x, ω ∈ visitEvent x ξ D η₀ →
    S18.ArcGeodesic (visitMetric x ξ D ω) (visitWitness x ξ D η₀).W (visitWitness x ξ D η₀).p₀
      (visitWitness x ξ D η₀).p₁ ((visitWitness x ξ D η₀).length (visitMetric x ξ D ω)).toReal
      (ordinaryGeodesic x ξ D (visitWitness x ξ D η₀) (upperReal x ξ D) (visitChoice x ξ D η₀).1 ω.1.1) ∧
    range (ordinaryGeodesic x ξ D (visitWitness x ξ D η₀) (upperReal x ξ D) (visitChoice x ξ D η₀).1 ω.1.1)
      ⊆ (visitWitness x ξ D η₀).K

theorem known (h6 : L9_6_actual) (hj : U9_5c_joint_actual) (hv : Visits_actual) (ha : U9_5a_actual) :
    ForGapExtractions (fun _ _ _ x ξ D => ∀ η₀ : ℝ, 0 < η₀ → Known x ξ D η₀) := by
  intro ξ D hD Ω _ _ x hu h0 h1 hg η₀ hη₀
  obtain ⟨hp, hs, he, he', hn, hr, hh, hl, hpos⟩ := hv ξ D hD Ω x hu h0 h1 hg η₀ hη₀
  obtain ⟨hm, hc⟩ := h6 ξ D hD Ω x hu h0 h1 hg
  have hC : (visitChoice x.val ξ D η₀).1 < upperReal x.val ξ D := by
    have := he'.trans_le (min_le_right _ _); linarith
  have hgd := (ha ξ D hD Ω x _ hs _ _ he hC).1.2
  exact ⟨x.property.1, hp, hm, hc, hs, he, he', hn, hr, hh, hl, hpos, hj ξ D hD Ω x hu h0 h1 hg η₀ hη₀,
    (sample_ae x.property.1 hgd).mono fun ω hω hE => hω hE.1⟩

end CriticalFK.P570
