import CriticalFK.P208Avoidance
import CriticalFK.P208CountableTests

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open Lib.N79_1Field Lib.N79_1Lwc LQGMetric
namespace CriticalFK.P208
open S10 Lib.N22_1 P202 P209

/-- A common conull set for the countable ambient test family suffices
for the avoidance product law in a subsequently selected subdomain. -/
theorem avoiding_layer_product_countable {U D : Window}
    (hD : ZBAdmissible D) (hDU : D ≤ U) (hne : (points D).Nonempty)
    {κ : Measure (Fld D)} [IsProbabilityMeasure κ]
    {m : ℂ → ℝ} (hm : LocallyIntegrableOn m (points D))
    (hH : InnerProductSpace.HarmonicOnNhd m (points D))
    (hκ : P201.Chars κ m D)
    {Z : Type*} [MeasurableSpace Z] {μ : Measure (Fld D × Z)} [IsFiniteMeasure μ]
    {a : Z → Layer} (ha : Measurable a) (hac : μ.map Prod.fst ≪ κ)
    (hp : ∀ (c : Comb), (∀ i : c.1, (block i.1.1 : Set ℂ) ⊆ points D) →
      ∀ F : Finset (ℕ × ℕ), kb F ⊆ points D → (points (fb F)).Nonempty →
      let φ := tst c D
      let ν := μ.restrict (Prod.snd ⁻¹' {z | fb F ≤ P201.off U (a z)})
      let E := energyReader (U := D) (fb F) (ambientVector (fb F) φ)
      ν.map (fun x => (E x.1, (x.1 φ - E x.1, x.2))) =
        (gaussianReal 0 (greenCov (points (fb F)) φ φ).toNNReal).prod
          (ν.map (fun x => (x.1 φ - E x.1, x.2)))) :
    let ν := μ.restrict (Prod.snd ⁻¹' {z | D ≤ P201.off U (a z)})
    ν = κ.prod ν.snd := by
  dsimp only
  apply field_mark_product_of_countable_char
  intro c hc S hS
  let φ := tst c D
  let ν := μ.restrict (Prod.snd ⁻¹' {z | D ≤ P201.off U (a z)})
  let Ψ : Z → ℂ := S.indicator (fun _ => 1)
  have hΨ : Measurable Ψ := measurable_const.indicator hS
  have hi : Integrable (fun x : Fld D × Z => Ψ x.2) ν :=
    Integrable.of_bound (hΨ.comp measurable_snd).aestronglyMeasurable 1
      (ae_of_all _ fun x => by by_cases hx : x.2 ∈ S <;> simp [Ψ, hx])
  have hh := avoiding_layer_character hD hDU hne hm hH hκ ha hac φ (hp c hc) hΨ hi
  have he : (fun x : Fld D × Z => cis (x.1 φ) * Ψ x.2) =
      (Prod.snd ⁻¹' S).indicator (fun x : Fld D × Z => cis (x.1 φ)) := by
    funext x
    by_cases hx : x.2 ∈ S <;> simp [Ψ, hx]
  have hw : (fun x : Fld D × Z => Ψ x.2) =
      (Prod.snd ⁻¹' S).indicator (fun _ => (1 : ℂ)) := rfl
  rw [he, hw, integral_indicator (measurable_snd hS),
    integral_indicator (measurable_snd hS), integral_const] at hh
  rw [hκ φ]
  change _ = charGaussian (∫ z, m z * φ z) (greenCov (points D) φ φ) * _
  simpa only [measureReal_def, Measure.restrict_apply_univ, smul_eq_mul,
    Complex.real_smul, mul_one] using hh

end CriticalFK.P208
