import CriticalFK.P890Plan

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory IGBlueprint MoT
open scoped ENNReal Classical

namespace CriticalFK.P1049
open S49 ST3 P719 P890

/-- A common measurable representative, with a measurable null envelope,
valid simultaneously for almost every positive perimeter. -/
def Representatives : Prop := E1_marks →
  ∀ (P : PField → Loop → Prop), FailureRegular P →
  ∀ n a b, 0 < a → a < b →
    AEMeasurable (badMass P n a b) (volume.restrict (Ioi (0 : ℝ))) ∧
    ∃ B Z : Set Core, MeasurableSet B ∧ MeasurableSet Z ∧
      (symmDiff (failure P n a b) B) ⊆ Z ∧
      ∀ᵐ l ∂volume.restrict (Ioi (0 : ℝ)), coreLaw l Z = 0

/-- Transport a single common representative through both one-round laws. -/
def Transport : Prop := ∀ (R : Reader), RoundLaw R →
  ∀ E B Z : Set Core, MeasurableSet B → MeasurableSet Z → symmDiff E B ⊆ Z →
    (∀ᵐ l ∂volume.restrict (Ioi (0 : ℝ)), coreLaw l Z = 0) →
    (∀ f : ℝ → ℝ≥0∞, Measurable f →
      ∫⁻ p, f (total p.1.1) * E.indicator (fun _ => 1) (view R p) ∂markedLaw =
      ∫⁻ l in Ioi (0 : ℝ), ENNReal.ofReal l⁻¹ * (f l * coreLaw l E)) ∧
    (∀ s σ, σ ≠ [] → ∀ f : ℝ → ℝ≥0∞, Measurable f →
      ∫⁻ p in At s σ, f (total p.1.1) *
        E.indicator (fun _ => 1) (view R (content s σ p)) ∂markedLaw =
      ∫⁻ x, (S44.cell s x σ).elim 0 (fun v =>
        f (total x.1) * coreLaw (total v.duo.1) E) ∂S44.duoLaw)

theorem Gap1_outline (rep : Representatives) (transport : Transport) : P890.Gap1 := by
  intro marks R P law reg
  refine ⟨?_, ?_, ?_⟩
  · intro n a b ha hab
    exact (rep marks P reg n a b ha hab).1
  · intro n a b ha hab
    obtain ⟨B, Z, hB, hZ, hsub, hz⟩ := (rep marks P reg n a b ha hab).2
    exact (transport R law _ B Z hB hZ hsub hz).1
  · intro n a b ha hab
    obtain ⟨B, Z, hB, hZ, hsub, hz⟩ := (rep marks P reg n a b ha hab).2
    exact (transport R law _ B Z hB hZ hsub hz).2

end CriticalFK.P1049

#print axioms CriticalFK.P1049.Gap1_outline
