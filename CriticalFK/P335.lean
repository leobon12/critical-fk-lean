import CriticalFK.S15StatementsEL
import CriticalFK.P335RingFlow
import CriticalFK.P335Rays
import CriticalFK.P335Select
import CriticalFK.P335Density

/-! P335: U8.1-cylinder, with exact (not only approximate) measurable flows. -/
noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace CriticalFK.P335
open CriticalFK.S15 CriticalFK.P30

/-- Exact minimum-energy flows and densities which depend measurably on the ring. -/
theorem measurable_ring_flow {Ω : Type*} [MeasurableSpace Ω] (a : Ω → JordanRing ℂ)
    (ha : Measurable a) (hJ : ∀ ω, (a ω).Jordan) :
    ∃ (Q : Ω → Measure (Curve ℂ)) (σ : Ω → ℂ → ℝ≥0∞),
      Measurable Q ∧ Measurable (Function.uncurry σ) ∧
      ∀ ω, IsProbabilityMeasure (Q ω) ∧ Q ω (a ω).through = 1 ∧
        IsTrafficDensity volume (Q ω) (σ ω) ∧
        energy volume (σ ω) = extremalLength volume (a ω).through := by
  obtain ⟨L, κ, hκ, hG⟩ := exists_measurable_code a ha hJ
  have hQ := measurable_rayLaw.comp hκ
  have hF := fun ω => ring_flow_ray ((hG ω).ringPar (hJ ω))
  simp only [ringRay_eq_sray] at hF
  choose h1 h2 τ h3 h4 h5 using hF
  obtain ⟨σ, hσ, hσ'⟩ := joint_density _ hQ τ h3 h5
  exact ⟨_, σ, hQ, hσ, fun ω => ⟨h1 ω, h2 ω, (hσ' ω).1, (hσ' ω).2.trans (h4 ω)⟩⟩

theorem U8_1_cylinder_of : CriticalFK.S15.U8_1_cylinder := by
  refine ⟨jordan_ring_flow, fun Ω _ _ a ha hJ η hη => ?_⟩
  obtain ⟨Q, σ, hQ, hσ, h⟩ := measurable_ring_flow a ha hJ
  refine ⟨Q, σ, hQ, hσ, fun ω => ⟨(h ω).1, (h ω).2.1, (h ω).2.2.1, ?_⟩⟩
  rw [(h ω).2.2.2]
  exact le_mul_of_one_le_left (by positivity) (ENNReal.one_le_ofReal.2 (by linarith))

end CriticalFK.P335
