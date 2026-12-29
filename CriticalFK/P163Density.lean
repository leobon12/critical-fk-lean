import CriticalFK.P163Endpoint

/-! Exact localized change of law. These identities hold before any limit
and preserve the unnormalized surviving mass. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Classical
namespace CriticalFK.P163
open S08

lemma map_with_density {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    (μ : Measure E) {φ : E → F} (hφ : Measurable φ)
    {g : F → ℝ≥0∞} (hg : Measurable g) :
    (μ.withDensity (g ∘ φ)).map φ = (μ.map φ).withDensity g := by
  ext A hA
  rw [Measure.map_apply hφ hA, withDensity_apply _ (hφ hA),
    withDensity_apply _ hA, setLIntegral_map hA hg hφ]
  rfl

lemma map_with_density_on {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    (μ : Measure E) {φ : E → F} (hφ : Measurable φ)
    {f : E → ℝ≥0∞} {g : F → ℝ≥0∞} (hg : Measurable g)
    {A : Set F} (hA : MeasurableSet A) (he : ∀ x, φ x ∈ A → f x = g (φ x)) :
    ((μ.withDensity f).map φ).restrict A = ((μ.map φ).restrict A).withDensity g := by
  rw [Measure.restrict_map hφ hA, restrict_withDensity (hφ hA),
    Measure.restrict_map hφ hA, ← map_with_density _ hφ hg]
  congr 1
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem (hφ hA)] with x hx
  exact he x hx

theorem peelingPath_density (h1 : S08.E5_1) {P : ℝ} (hP : 1 < P)
    (b : SideLengths) (h : ℝ≥0) {δ M : ℝ} (hδ : 0 < δ)
    {A : Set VectorPath} (hA : MeasurableSet A)
    (ha : A ⊆ {p | CompactSurvival h δ M p}) :
    (peelingPathLaw P b h).restrict A =
      (((rawWordLaw S03.cStar S03.f S03.gTilde
        ⌊F05.peelingTime P * (h : ℝ)⌋₊).map
          (scaledWordPath P (scaledStart P b))).restrict A).withDensity
            (pathLikelihood P b h) := by
  unfold peelingPathLaw
  rw [h1.2.2.2.2.2.1]
  apply map_with_density_on _ (measurable_scaledWordPath _ _ _)
    (measurable_pathLikelihood _ _ _) hA
  intro w hw
  exact wordLikelihood_on_compact hP b h δ M hδ w (ha hw)

#print axioms peelingPath_density
end CriticalFK.P163
