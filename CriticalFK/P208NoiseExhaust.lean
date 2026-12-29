import CriticalFK.P208NoiseLimit
import CriticalFK.P208NoiseCharacters

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
namespace CriticalFK.P208

/-- Exact finite-stage identities pass to the limit against an integrable
weight. This uses the unconditioned remainder limit, not a mean identity
assumed after selecting an event. -/
theorem noise_character_limit {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X r : Ω → ℝ} {R : ℕ → Ω → ℝ} {v : ℝ} {vₙ : ℕ → ℝ}
    {Ψ : Ω → ℂ} (hΨ : Integrable Ψ μ)
    (hR : ∀ n, AEMeasurable (R n) μ)
    (hr : ∀ᵐ x ∂μ, Tendsto (fun n => R n x) atTop (𝓝 (r x)))
    (hv : Tendsto vₙ atTop (𝓝 v))
    (hf : ∀ n, (∫ x, cis (X x) * Ψ x ∂μ) =
      charGaussian 0 (vₙ n) * ∫ x, cis (R n x) * Ψ x ∂μ) :
    (∫ x, cis (X x) * Ψ x ∂μ) =
      ∫ x, charGaussian (r x) v * Ψ x ∂μ := by
  have ht : Tendsto (fun n => ∫ x, cis (R n x) * Ψ x ∂μ) atTop
      (𝓝 (∫ x, cis (r x) * Ψ x ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => ‖Ψ x‖)
      (fun n => (Lib.N27_1Fin.cis_cont.measurable.comp_aemeasurable (hR n)).aestronglyMeasurable.mul
        hΨ.aestronglyMeasurable) hΨ.norm
    · exact fun n => ae_of_all _ fun x => by
        change ‖cis (R n x) * Ψ x‖ ≤ ‖Ψ x‖
        rw [norm_mul, Lib.N27_1Fin.norm_cis_one, one_mul]
    · filter_upwards [hr] with x hx
      exact ((Lib.N27_1Fin.cis_cont.tendsto _).comp hx).mul_const _
  have hc : Tendsto (fun n => charGaussian 0 (vₙ n)) atTop (𝓝 (charGaussian 0 v)) :=
    (P201.charG_cont.tendsto _).comp (tendsto_const_nhds.prodMk_nhds hv)
  have he : (∫ x, cis (X x) * Ψ x ∂μ) =
      charGaussian 0 v * ∫ x, cis (r x) * Ψ x ∂μ :=
    tendsto_nhds_unique tendsto_const_nhds ((hc.mul ht).congr fun n => (hf n).symm)
  rw [he, ← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    change charGaussian 0 v * (cis (r x) * Ψ x) = charGaussian (r x) v * Ψ x
    rw [← mul_assoc, mul_comm (charGaussian 0 v), Lib.N21_2Fin.cis_charGaussian, zero_add]

/-- In particular the nonpenetrating alternative keeps the original
constant-data Gaussian character with every retained weight. -/
theorem noise_character_limit_constant {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → ℝ} {R : ℕ → Ω → ℝ} {m v : ℝ} {vₙ : ℕ → ℝ}
    {Ψ : Ω → ℂ} (hΨ : Integrable Ψ μ)
    (hR : ∀ n, AEMeasurable (R n) μ)
    (hr : ∀ᵐ x ∂μ, Tendsto (fun n => R n x) atTop (𝓝 m))
    (hv : Tendsto vₙ atTop (𝓝 v))
    (hf : ∀ n, (∫ x, cis (X x) * Ψ x ∂μ) =
      charGaussian 0 (vₙ n) * ∫ x, cis (R n x) * Ψ x ∂μ) :
    (∫ x, cis (X x) * Ψ x ∂μ) = charGaussian m v * ∫ x, Ψ x ∂μ := by
  rw [noise_character_limit hΨ hR hr hv hf, integral_const_mul]

/-- The almost-sure subsequence established under the original field law
survives a counting experiment whenever its field marginal is absolutely
continuous. The count itself need not be normalized. -/
theorem noise_remainder_counted_ae {U W : Window}
    (hU : LQGMetric.ZBAdmissible U) (hWU : W ≤ U)
    {κ : Measure (Fld U)} [IsProbabilityMeasure κ]
    {m : ℂ → ℝ} (hm : LocallyIntegrableOn m (points U))
    (hH : InnerProductSpace.HarmonicOnNhd m (points W))
    (hκ : P201.Chars κ m W) (φ : Test U) (B : ℕ → Window)
    (hB : ∀ n, B n ≤ W) (hne : ∀ n, (points (B n)).Nonempty)
    (hex : ∀ K : Set ℂ, IsCompact K → K ⊆ points W → ∀ᶠ n in atTop, K ⊆ points (B n))
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {T : Ω → Fld U}
    (hT : AEMeasurable T μ) (hac : μ.map T ≪ κ) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ x ∂μ,
      Tendsto (fun n => T x φ - energyReader (B (ns n))
        (Lib.N22_1.ambientVector (B (ns n)) φ) (T x)) atTop (𝓝 (∫ z, m z * φ z)) := by
  obtain ⟨ns, hns, hae⟩ := chars_noise_remainder_ae_subseq hU hWU hm hH hκ φ B hB hne hex
  exact ⟨ns, hns, ae_of_ae_map hT (hac.ae_le hae)⟩

end CriticalFK.P208
