import CriticalFK.P719Plan

/-! P888: the root, conditional-cell, and perimeter parts of one round. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.P888
open S49 ST3 P719

/-- The joint area-marked root law, with the original parent perimeter. -/
def RootLaw : Prop := ∀ R : Reader, Reads R →
  AEMeasurable (view R) markedLaw ∧
  ∀ Φ : ℝ × Core → ℝ≥0∞, Measurable Φ →
    ∫⁻ p, Φ (total p.1.1, view R p) ∂markedLaw =
      ∫⁻ l in Ioi (0 : ℝ), ENNReal.ofReal l⁻¹ *
        ∫⁻ y, Φ (l, y) ∂coreLaw l

/-- The marked conditional-cell law, localized at the parent perimeter. -/
def CellLaw : Prop := S41.C1 → S41.C2 → ∀ R : Reader, Reads R →
  (∀ (s : Side) (σ : List ℕ), σ ≠ [] →
    NullMeasurableSet (At s σ) markedLaw ∧
      AEMeasurable (fun p => view R (content s σ p))
        (markedLaw.restrict (At s σ))) ∧
  ∀ (s : Side) (σ : List ℕ), σ ≠ [] →
    ∀ Φ : ℝ × Core → ℝ≥0∞, Measurable Φ →
      ∫⁻ p in At s σ, Φ (total p.1.1, view R (content s σ p)) ∂markedLaw =
        ∫⁻ x, (S44.cell s x σ).elim 0 (fun v =>
          ∫⁻ y, Φ (total x.1, y) ∂coreLaw (total v.duo.1)) ∂S44.duoLaw

/-- The unmarked lengths, their weighted marginal, and null-set avoidance. -/
def Perimeters : Prop := S41.C1 → S41.C2 →
  (∀ f : ℝ → ℝ≥0∞, Measurable f →
    ∫⁻ x, f (total x.1) * wholeLen x ^ 2 ∂S44.duoLaw =
      ∫⁻ l in Ioi (0 : ℝ), f l * ENNReal.ofReal l) ∧
  (∀ᵐ x ∂S44.duoLaw,
    wholeLen x = ENNReal.ofReal (total x.1) ∧ 0 < total x.1 ∧
    ∀ s σ v, S44.cell s x σ = some v →
      wholeLen v.duo = ENNReal.ofReal (total v.duo.1) ∧ 0 < total v.duo.1) ∧
  ∀ N : Set ℝ, MeasurableSet N → volume N = 0 →
    ∀ᵐ x ∂S44.duoLaw, ∀ s σ v, S44.cell s x σ = some v → total v.duo.1 ∉ N

theorem outline (hr : RootLaw) (hc : CellLaw) (hp : Perimeters) : P719.Gap1 := by
  intro c1 c2 R hR
  exact ⟨(hr R hR).1, (hr R hR).2, (hp c1 c2).1, (hp c1 c2).2.1,
    (hc c1 c2 R hR).1, (hc c1 c2 R hR).2, (hp c1 c2).2.2⟩

end CriticalFK.P888
#print axioms CriticalFK.P888.outline
