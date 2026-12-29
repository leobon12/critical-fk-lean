import CriticalFK.P208NoiseExhaust
import CriticalFK.P208NoiseDisintegrate

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open LQGMetric
namespace CriticalFK.P208
open Lib.N22_1

/-- Exhausting a domain with independent intrinsic noise recovers its
original Gaussian character against every retained integrable weight.
Only absolute continuity with the original field law is used for the
remainder limit; the observed experiment is allowed to be unnormalized. -/
theorem gaussian_character_of_exhausting_noise {U W : Window}
    (hU : ZBAdmissible U) (hWU : W ≤ U)
    {κ : Measure (Fld U)} [IsProbabilityMeasure κ]
    {m : ℂ → ℝ} (hm : LocallyIntegrableOn m (points U))
    (hH : InnerProductSpace.HarmonicOnNhd m (points W))
    (hκ : P201.Chars κ m W) (φ : Test U) (B : ℕ → Window)
    (hB : ∀ n, B n ≤ W) (hne : ∀ n, (points (B n)).Nonempty)
    (hex : ∀ K : Set ℂ, IsCompact K → K ⊆ points W → ∀ᶠ n in atTop, K ⊆ points (B n))
    {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
    {μ : Measure Ω} [SFinite μ] {T : Ω → Fld U} {G : Ω → Z}
    (hT : Measurable T) (hG : Measurable G) (hac : μ.map T ≪ κ)
    (hp : ∀ n,
      let E := fun x => energyReader (B n) (ambientVector (B n) φ) (T x)
      let R := fun x => (T x φ - E x, G x)
      μ.map (fun x => (E x, R x)) =
        (gaussianReal 0 (greenCov (points (B n)) φ φ).toNNReal).prod (μ.map R))
    {Ψ : Z → ℂ} (hΨ : Measurable Ψ) (hi : Integrable (Ψ ∘ G) μ) :
    (∫ x, cis (T x φ) * Ψ (G x) ∂μ) =
      charGaussian (∫ z, m z * φ z) (greenCov (points W) φ φ) * ∫ x, Ψ (G x) ∂μ := by
  obtain ⟨ns, hns, hae⟩ :=
    noise_remainder_counted_ae hU hWU hm hH hκ φ B hB hne hex hT.aemeasurable hac
  have hv := Root80_5.greenCov_exhaust hU φ hWU (fun n => points (B n))
    (fun n => (B n).isOpen) hB hex W.isOpen
  change Tendsto (fun n => greenCov (points (B n)) φ φ) atTop
    (𝓝 (greenCov (points W) φ φ)) at hv
  let E := fun n x => energyReader (B n) (ambientVector (B n) φ) (T x)
  have hE : ∀ n, Measurable (E n) :=
    fun n => (measurable_energyReader _ _).comp hT
  have hR : ∀ n, Measurable (fun x => T x φ - E n x) :=
    fun n => ((measurable_distOn_apply φ).comp hT).sub (hE n)
  apply noise_character_limit_constant hi (fun n => (hR (ns n)).aemeasurable)
    hae (hv.comp hns.tendsto_atTop)
  intro n
  have he := noise_product_character (hE (ns n)) ((hR (ns n)).prodMk hG)
    (Lib.N26_1Fin.greenCov_nonneg hU ((hB (ns n)).trans hWU) φ) (hp (ns n))
    measurable_fst (hΨ.comp measurable_snd)
  have hc (v w : ℝ) : v + (w - v) = w := by ring
  simpa only [Function.comp_apply, hc] using he

end CriticalFK.P208
