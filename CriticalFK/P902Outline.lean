import CriticalFK.P622Plan
import CriticalFK.P91Circle

/-! P902: the two geometric obligations and the exact assembly. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric IGBlueprint MoT
open scoped Classical
namespace CriticalFK.P902
open S49 P622

/-- A closed parametrization with the required punctured values. -/
def SideChart (v : ValidInput) (s : Bool) (z l : ℂ) (f : ℂ → ℂ) : Prop :=
  ∃ e : S08.SphereClosureMap, Function.Injective e ∧
    (∀ w ∈ ring 0, S08.closureExtension e (rootMap z (w / l)) = v.M.symm (pt (f w))) ∧
    ∃ (N : ST3.Sphere ≃ₜ ST3.Sphere) (φ : ℂ → ℂ), ST2.IsMobius N ∧
      DifferentiableOn ℂ φ (ball 0 1) ∧ InjOn φ (ball 0 1) ∧
      (fun w => N (pt (φ w))) '' ball 0 1 = S08.sideDomain v.L s ∧
      ∀ w ∈ ball (0 : ℂ) 1, S08.closureExtension e w = N (pt (φ w))

/-- The geometry needed for the inside, independent of fields and measures. -/
def InnerCharts : Prop := ∀ (v : ValidInput) (b : ℂ → ℂ),
  RingChart 0 (inside v.r.1.2) (flat v.r.1.2.trace) v.r.2.1 b →
  ContinuousOn b (P615.cring 0) → InjOn b (P615.cring 0) →
  ∀ z l : ℂ, ‖z‖ < 1 → ‖l‖ = 1 → SideChart v false z l b

/-- The geometry needed for the outside, using its closed inverted map. -/
def OuterCharts : Prop := ∀ (v : ValidInput) (c g : ℂ → ℂ),
  RingChart 0 (outside deletedPlane v.r.1.2) (flat v.r.1.2.trace) v.r.2.1 c →
  ContinuousOn g (P615.cring 0) → InjOn g (P615.cring 0) →
  RingChart 0 ((fun z : ℂ => z⁻¹) ⁻¹' outside deletedPlane v.r.1.2)
    ((fun z : ℂ => z⁻¹) ⁻¹' flat v.r.1.2.trace) v.r.2.1⁻¹ g →
  EqOn (fun z => (c z)⁻¹) g (ring 0 ∪ S04.boundaryCircle) →
  ∀ z l : ℂ, ‖z‖ < 1 → ‖l‖ = 1 → SideChart v true z l c

theorem Gap1_outline (hI : InnerCharts) (hO : OuterCharts) : P622.Gap1 := by
  intro v
  obtain ⟨z₁, z₂, u₁, u₂, h₁, h₂, -, hphase⟩ := v.pair
  obtain ⟨b, hb, hbc, hbi, hbf, -⟩ := inner_ring_data v
  obtain ⟨c, g, hc, hcf, -, hgc, hgi, hg, he⟩ := outer_ring_data v
  have label_norm (h : PField) (u : ℝ) : ‖label 2 h u‖ = 1 := by
    exact P91.label_mem _ (by show ‖(1 : ℂ)‖ = 1; simp) u
  obtain ⟨e₁, hi₁, hv₁, ht₁⟩ := hI v b hb hbc hbi z₁ _ h₁.mem (label_norm _ _)
  obtain ⟨e₂, hi₂, hv₂, ht₂⟩ := hO v c g hc hgc hgi hg he z₂ _ h₂.mem (label_norm _ _)
  refine ⟨{ e := fun s => if s then e₂ else e₁
            inj := ?_
            z₁ := z₁, z₂ := z₂, u₁ := u₁, u₂ := u₂, b := b, c := c
            first := h₁, second := h₂, phase := hphase, inner := hb, outer := hc
            radiusZero := outer_radius_zero v, innerField := hbf, outerField := hcf
            firstValues := hv₁, secondValues := hv₂, chart := ?_ }⟩
  · intro s; cases s <;> assumption
  · intro s; cases s <;> assumption

end CriticalFK.P902
