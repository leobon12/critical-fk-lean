import CriticalFK.P801LocalDefs

/-! The extremal part of the crosscut argument, with the full records retained. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1020
open LQGMetric (DistOn)
open InteractingSLE (upperHalfPlaneOpens)

/-- A boundary contact is incompatible with containment in a set whose
closure lies in the open parent. Only one contact point is needed. -/
theorem not_contact_of_closure_subset {X : Type*} [TopologicalSpace X]
    {Q C N : Set X} (hQ : IsOpen Q) (hC : closure C ⊆ Q) (hN : N ⊆ C) :
    ¬ (closure N ∩ frontier Q).Nonempty := by
  rintro ⟨x, hxN, hxQ⟩
  have hx : x ∈ Q := hC (closure_mono hN hxN)
  exact (disjoint_frontier_iff_isOpen.mpr hQ).le_bot ⟨hxQ, hx⟩

/-- Monotonicity converts extremal equality of complementary components
into containment in an original two-valued component. -/
theorem component_subset_of_union_eq {A B : Set ℂ} {z : ℂ}
    (he : connectedComponentIn (H \ (A ∪ B)) z =
      connectedComponentIn (H \ B) z) :
    connectedComponentIn (H \ B) z ⊆ connectedComponentIn (H \ A) z := by
  rw [← he]
  exact connectedComponentIn_mono z (by intro x hx; exact ⟨hx.1, fun ha => hx.2 (Or.inl ha)⟩)

/-- All stochastic hypotheses needed by the extremal theorem are explicit.
The open side is `H \ B`; `B` itself is the local set. This theorem makes
no independence assertion after restricting to the recorded event. -/
theorem ae_component_subset (hX : X6.Extremal)
    {Ω : Type} (𝒢 𝒦 𝒥 : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → DistOn upperHalfPlaneOpens) (A B : Ω → Set ℂ)
    (gA gB gC : Ω → DistOn upperHalfPlaneOpens) (vA vB vC : Ω → ℂ → ℝ)
    (hh : LQGMetric.IsZeroBoundaryGFF upperHalfPlaneOpens h P)
    (hA : P25.LSet 𝒢 P h A gA vA) (hB : P25.LSet 𝒦 P h B gB vB)
    (hC : P25.LSet 𝒥 P h (fun ω => A ω ∪ B ω) gC vC)
    (hAJ : 𝒢 ≤ 𝒥) (hBJ : 𝒦 ≤ 𝒥) (K : ℝ) (hK : 0 < K)
    (hk : P801.BoundedFullMean P gA K) (z : ℂ) (hz : 0 < z.im)
    (hzA : ∀ᵐ ω ∂P, z ∉ A ω) (G : Set Ω) (hG : MeasurableSet[𝒦] G)
    (hzB : ∀ᵐ ω ∂P, ω ∈ G → z ∉ B ω)
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (hv : ∀ᵐ ω ∂P, ω ∈ G →
      ∀ y ∈ connectedComponentIn (H \ B ω) z, y ∉ A ω →
        σ * vA ω y ≤ σ * vB ω y) :
    ∀ᵐ ω ∂P, ω ∈ G →
      connectedComponentIn (H \ B ω) z ⊆ connectedComponentIn (H \ A ω) z := by
  have he := hX Ω 𝒢 𝒦 𝒥 P h A B gA gB gC vA vB vC hh hA hB hC
    hAJ hBJ K hK hk z hz hzA G hG hzB σ hσ hv
  exact he.mono fun ω hω hωG => component_subset_of_union_eq (hω hωG)

/-- Once extremal containment is known, a physical endpoint impression
contradicts compact child containment, even if both impressions coincide. -/
theorem ae_no_contact_of_component_subset
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (A B : Ω → Set ℂ) (z : ℂ) (G : Set Ω)
    (f : Ω → ℂ → ST3.Sphere) (Q : Ω → Set ST3.Sphere)
    (hQ : ∀ᵐ ω ∂P, IsOpen (Q ω))
    (hc : ∀ᵐ ω ∂P, ω ∈ G →
      closure (f ω '' connectedComponentIn (H \ A ω) z) ⊆ Q ω)
    (hs : ∀ᵐ ω ∂P, ω ∈ G →
      connectedComponentIn (H \ B ω) z ⊆ connectedComponentIn (H \ A ω) z)
    (he : ∀ᵐ ω ∂P, ω ∈ G →
      (closure (f ω '' connectedComponentIn (H \ B ω) z) ∩ frontier (Q ω)).Nonempty) :
    ∀ᵐ ω ∂P, ω ∉ G := by
  filter_upwards [hQ, hc, hs, he] with ω hωQ hωc hωs hωe hωG
  exact not_contact_of_closure_subset hωQ (hωc hωG)
    (image_mono (hωs hωG)) (hωe hωG)

end CriticalFK.P1020
