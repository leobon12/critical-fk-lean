import CriticalFK.S08DefsCuts
import CriticalFK.P192Jordan

/-! P495: lifting a trace correspondence to a correspondence of simple loops. -/
noncomputable section
open Set
namespace CriticalFK.P495

/-- A chart agreeing on the disk trace has the prescribed image trace. -/
theorem trace_map_of_planar {η : ST3.Loop} {e : S08.SphereClosureMap}
    (H : ST3.Sphere ≃ₜ ST3.Sphere) (hi : OnePoint.infty ∉ η.trace)
    (he : ∀ z : ℂ, OnePoint.some z ∈ η.trace → H (OnePoint.some z) = S08.closureExtension e z) :
    (η.map H).trace = S08.closureExtension e '' {z : ℂ | OnePoint.some z ∈ η.trace} := by
  rw [P192.trace_map]
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    induction z using OnePoint.rec with
    | infty => exact (hi hz).elim
    | coe z => exact ⟨z, hz, (he z hz).symm⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨OnePoint.some z, hz, he z hz⟩

/-- The trace-only cut decoration determines full loops when both collections are simple.
The ambient extension may be any homeomorphism agreeing with the chart on those traces. -/
theorem decoration_loops {Γ Δ : ST3.LoopCollection} {U : Set ST3.Sphere}
    {e : S08.SphereClosureMap} (hd : S08.InteriorDecoration Γ Δ U e)
    (hΓ : ∀ i : ST3.Occurrence Γ, (ST3.occurrenceLoop i).IsSimple)
    (hΔ : ∀ i : ST3.Occurrence Δ, (ST3.occurrenceLoop i).IsSimple)
    (hi : ∀ i : ST3.Occurrence Δ, OnePoint.infty ∉ (ST3.occurrenceLoop i).trace)
    (H : ST3.Sphere ≃ₜ ST3.Sphere)
    (he : ∀ (i : ST3.Occurrence Δ) (z : ℂ), OnePoint.some z ∈ (ST3.occurrenceLoop i).trace →
      H (OnePoint.some z) = S08.closureExtension e z) :
    ∃ b : ST3.Occurrence Δ ≃ {i : ST3.Occurrence Γ | (ST3.occurrenceLoop i).trace ⊆ U},
      ∀ i, ST3.occurrenceLoop (b i).val = (ST3.occurrenceLoop i).map H := by
  obtain ⟨b, hb⟩ := hd
  refine ⟨b, fun i => ?_⟩
  exact P192.simple_eq_of_trace (hΓ _) (P192.simple_map H (hΔ i))
    ((hb i).trans (trace_map_of_planar H (hi i) (he i)).symm)

#print axioms trace_map_of_planar
#print axioms decoration_loops
end CriticalFK.P495
