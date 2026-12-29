import CriticalFK.F01ChartConstruction

/-! Locality, gluing, and composition for holomorphic functions on the surface. -/

noncomputable section
open Set Filter Topology
open IGBlueprint (Sph)

namespace CriticalFK.F01.SidePairing
variable {n : ℕ} (P : SidePairing n)

theorem IsHolomorphicOn.congr {f g : P.Space → ℂ} {U : Set P.Space}
    (hf : P.IsHolomorphicOn f U) (hU : IsOpen U) (he : EqOn g f U) :
    P.IsHolomorphicOn g U := by
  refine ⟨hf.1.congr he, ?_⟩
  intro c hc z hz hx
  apply (hf.2 c hc z hz hx).congr_of_eventuallyEq
  filter_upwards [(c.continuousAt_symm hz) (hU.mem_nhds hx)] with w hw
  exact he hw

theorem IsHolomorphicOn.union {f : P.Space → ℂ} {U V : Set P.Space}
    (hf : P.IsHolomorphicOn f U) (hg : P.IsHolomorphicOn f V)
    (hU : IsOpen U) (hV : IsOpen V) : P.IsHolomorphicOn f (U ∪ V) := by
  refine ⟨hf.1.union_of_isOpen hg.1 hU hV, ?_⟩
  intro c hc z hz hx
  rcases hx with hx | hx
  · exact hf.2 c hc z hz hx
  · exact hg.2 c hc z hz hx

theorem IsHolomorphicOn.comp {f : P.Space → ℂ} {U : Set P.Space}
    (hf : P.IsHolomorphicOn f U) {g : ℂ → ℂ} {V : Set ℂ}
    (hV : IsOpen V) (hg : DifferentiableOn ℂ g V) (hm : MapsTo f U V) :
    P.IsHolomorphicOn (g ∘ f) U := by
  refine ⟨hg.continuousOn.comp hf.1 hm, ?_⟩
  intro c hc z hz hx
  exact (hg.differentiableAt (hV.mem_nhds (hm hx))).comp z (hf.2 c hc z hz hx)

theorem isHolomorphicOn_of_local {f : P.Space → ℂ} {U : Set P.Space}
    (hlocal : ∀ x ∈ U, ∃ V : Set P.Space, IsOpen V ∧ x ∈ V ∧ P.IsHolomorphicOn f V) :
    P.IsHolomorphicOn f U := by
  constructor
  · intro x hx
    obtain ⟨V, hV, hxV, hf⟩ := hlocal x hx
    exact (hf.1.continuousAt (hV.mem_nhds hxV)).continuousWithinAt
  · intro c hc z hz hx
    obtain ⟨V, _, hxV, hf⟩ := hlocal _ hx
    exact hf.2 c hc z hz hxV

theorem holomorphicOn_chart_comp (S : P.Space ≃ₜ Sph)
    (c : OpenPartialHomeomorph P.Space ℂ) (hc : P.IsHolomorphicChart c)
    {V : Set ℂ} (hV : IsOpen V) {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g V) :
    P.IsHolomorphicOn (g ∘ c) (c.source ∩ c ⁻¹' V) := by
  have hf : P.IsHolomorphicOn c (c.source ∩ c ⁻¹' V) :=
    IsHolomorphicOn.mono P (hc.isHolomorphicOn P S) inter_subset_left
  exact IsHolomorphicOn.comp P hf hV hg (fun _ hx => hx.2)

end CriticalFK.F01.SidePairing
