import CriticalFK.P1065Defs

/-! The corrected comparison interface. The other
half is stated for an unselected law `P₀` with field law `auxiliaryLaw`, and
`P` is `P₀` conditioned on an event of the BASE record. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1207
open S10 P801 P1018 P1065

/-- Corrected `P1065.IsOverlap`. Conditioning on the existence of a base wall
tilts the field inside the other side, so the other side is fresh only before
that conditioning. -/
structure IsOverlap (d : Overlap) (P : Measure d.Ω) : Prop where
  isBase : IsBase d P
  lift : ∀ᵐ ω ∂P, d.K ω = shift (d.K' ω) ((d.shifts ω : ℝ) * commonPeriod)
  measurable_shifts : Measurable d.shifts
  other : ∃ (P₀ : Measure d.Ω) (B : Set d.Ω),
    IsProbabilityMeasure P₀ ∧ MeasurableSet[d.base] B ∧ P = ProbabilityTheory.cond P₀ B ∧
    P₀.map (fun ω => reduceField commonPeriod (d.K ω)) = auxiliaryLaw ∧
    (∀ᵐ ω ∂P₀, d.K ω = shift (d.K' ω) ((d.shifts ω : ℝ) * commonPeriod)) ∧
    ∃ (𝒪 : MeasurableSpace d.Ω) (g : d.Ω → PlaneField),
    @MeasurableSpace.CountablyGenerated d.Ω 𝒪 ∧ Measurable[𝒪] d.other ∧
    FullRecordOn (mΩ := d.mΩ) 𝒪 P₀ ⊤ d.G d.K' g d.V ∧
    Measurable[𝒪] (fun ω => if ω ∈ d.G then 0 else d.K' ω) ∧
    (∀ᵐ ω ∂P₀, ω ∈ d.G → (d.other ω).Valid ∧
      ∀ φ : PlaneTest, tsupport φ ⊆ points (d.V ω) →
        g ω φ = (d.other ω).datum d.oside * mass φ) ∧
    LQGMetric.CondIndepEv
      (MeasurableSpace.comap (fun ω => reduceField commonPeriod (d.K ω)) inferInstance)
      (d.child ⊔ MeasurableSpace.comap d.K inferInstance)
      (𝒪 ⊔ MeasurableSpace.comap d.K' inferInstance) P₀

/-- `P1065.OverlapCover` with the corrected interface; the text is unchanged. -/
def OverlapCover (a b : ST3.Sphere) (ρ σ : Measure WallSample)
    [IsFiniteMeasure ρ] [IsFiniteMeasure σ] : Prop :=
  ∃ (ι : Type) (_ : Countable ι) (d : ι → Overlap) (P : ∀ n, Measure (d n).Ω),
    (∀ n, IsOverlap (d n) (P n)) ∧
    ∀ A : Config → Prop, (∀ n, ∀ᵐ ω ∂P n, ω ∈ (d n).G → A ((d n).config ω)) →
      ∀ᵐ y ∂fullPair ρ σ, ∀ (W V : S10.Wall) (s t : Side) (h : PlaneField) (c e : ℝ),
        Occurs y.2.1 W → Occurs y.2.2 V → a ∉ W.side s → b ∉ V.side t →
        IsRealLift y.1 h → AngularTrace h (sideChart W s) c →
        AngularTrace h (sideChart V t) e → A ⟨y.2.1, W, s, V, t, e - c⟩

/-- Corrected `P1065.Gap3`. -/
def Gap3 : Prop := ∀ (a b : ST3.Sphere) (ρ σ : Measure WallSample)
  [IsProbabilityMeasure ρ] [IsProbabilityMeasure σ],
  RootLaw a ρ → RootLaw b σ → OverlapCover a b ρ σ

end CriticalFK.P1207
