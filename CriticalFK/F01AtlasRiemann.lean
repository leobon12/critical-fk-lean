import CriticalFK.F01AtlasUniformization

/-! Planar Riemann mapping normalizes charts without changing their sources. -/
noncomputable section
open Set Metric
open IGBlueprint (Sph)

namespace CriticalFK.F01.ComplexAtlas
variable {X : Type*} [TopologicalSpace X] (A : ComplexAtlas X)

theorem normalize_chart (S : X ≃ₜ Sph) (c : OpenPartialHomeomorph X ℂ)
    (hc : A.IsHolomorphicChart c) (hconn : IsConnected c.target)
    (hsc : IsSimplyConnected c.target) (hne : c.target ≠ univ) :
    ∃ d : OpenPartialHomeomorph X ℂ, A.IsHolomorphicChart d ∧
      d.source = c.source ∧ d.target = ball 0 1 := by
  obtain ⟨z, hz⟩ := hconn.nonempty
  obtain ⟨φ, hφ, _⟩ := InteractingSLE.exists_isConformalBijection_ball
    c.open_target hconn hsc hne hz
  have hh : A.IsHolomorphicOn (φ ∘ c) c.source :=
    IsHolomorphicOn.comp A (hc.isHolomorphicOn A S) c.open_target hφ.1 c.mapsTo
  have hi : InjOn (φ ∘ c) c.source := hφ.2.injOn.comp c.injOn c.mapsTo
  refine ⟨A.chartFromInjection S c.open_source hh.1 hi,
    A.chartFromInjection_holomorphic S c.open_source hh hi, rfl, ?_⟩
  change (φ ∘ c) '' c.source = ball 0 1
  rw [image_comp, c.image_source_eq_target, hφ.2.image_eq]

theorem exists_uniformization_of_two_simplyConnected_charts [CompactSpace X]
    (S : X ≃ₜ Sph) (c d : OpenPartialHomeomorph X ℂ)
    (hc : A.IsHolomorphicChart c) (hd : A.IsHolomorphicChart d)
    (hconn : IsConnected c.target) (hsc : IsSimplyConnected c.target)
    (hne : c.target ≠ univ) (hcover : c.source ∪ d.source = univ) :
    ∃ f : X ≃ₜ Sph, A.IsUniformization f := by
  obtain ⟨a, ha, has, hat⟩ := A.normalize_chart S c hc hconn hsc hne
  exact A.exists_uniformization_of_two_charts S a d ha hd hat (by rwa [has])

end CriticalFK.F01.ComplexAtlas
