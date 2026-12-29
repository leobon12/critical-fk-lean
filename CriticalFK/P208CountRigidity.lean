import CriticalFK.P208NoisePreserves
import CriticalFK.P208LayerCountJoint

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open LQGMetric
namespace CriticalFK.P208
open Lib.N22_1

/-- An observation which can be counted from outside every member of an
exhaustion of the fresh domain preserves every field character, jointly
with every integrable function of the mark. The original Gaussian law
supplies the remainder limit before the observation is made. -/
theorem gaussian_count_character_of_local_versions {U W : Window}
    (hU : ZBAdmissible U) (hWU : W ≤ U)
    {κ : Measure (Fld U)} [IsProbabilityMeasure κ]
    {m : ℂ → ℝ} (hm : LocallyIntegrableOn m (points U))
    (hH : InnerProductSpace.HarmonicOnNhd m (points W))
    (hκ : P201.Chars κ m W) (B : ℕ → Window)
    (hB : ∀ n, B n ≤ W) (hne : ∀ n, (points (B n)).Nonempty)
    (hex : ∀ S : Set ℂ, IsCompact S → S ⊆ points W →
      ∀ᶠ n in atTop, S ⊆ points (B n))
    {Z : Type*} [MeasurableSpace Z] (K : Kernel (Fld U) Z) [IsSFiniteKernel K]
    (hlocal : ∀ n, ∃ C : Window, C ≤ U ∧ Disjoint (points C) (points (B n)) ∧
      ∃ L : Kernel (Fld C) Z, IsSFiniteKernel L ∧
        ∀ᵐ T ∂κ, K T = L (restrictField C T))
    (φ : Test U) {Ψ : Z → ℂ} (hΨ : Measurable Ψ)
    (hi : Integrable (fun x : Fld U × Z => Ψ x.2) (κ.compProd K)) :
    (∫ x, cis (x.1 φ) * Ψ x.2 ∂κ.compProd K) =
      charGaussian (∫ z, m z * φ z) (greenCov (points W) φ φ) *
        ∫ x, Ψ x.2 ∂κ.compProd K := by
  have hac : (κ.compProd K).map Prod.fst ≪ κ := by
    simpa only [id_eq, Measure.map_id] using map_compProd_first_ac κ K measurable_id
  apply gaussian_character_of_exhausting_noise hU hWU hm hH hκ φ B hB hne hex
    measurable_fst measurable_snd hac _ hΨ hi
  intro n
  obtain ⟨C, hCU, hCB, L, hL, he⟩ := hlocal n
  let := hL
  have hk : κ.compProd K =
      κ.compProd (L.comap (restrictField C) (P201.res_meas hCU)) :=
    Measure.compProd_congr he
  rw [hk]
  let E := energyReader (U := U) (B n) (ambientVector (B n) φ)
  let R := fun T : Fld U => (T φ - E T, restrictField C T)
  have hE : Measurable E := measurable_energyReader _ _
  have hR : Measurable R := ((measurable_distOn_apply φ).sub hE).prodMk
    (P201.res_meas hCU)
  have hp := chars_energyReader_count_product hU hWU (hB n) (hne n) hCU hCB
    hm (fun z hz => hH z (hB n hz)) hκ φ L
  have hread := map_compProd_readout κ hR
    (L.comap (restrictField C) (P201.res_meas hCU))
    (L.comap Prod.snd measurable_snd) (ae_of_all _ fun _ => rfl)
  change (κ.compProd (L.comap (restrictField C) (P201.res_meas hCU))).map
    (fun x => (E x.1, (R x.1, x.2))) = _ at hp
  rw [← hread] at hp
  exact noise_product_readout (hE.comp measurable_fst)
    ((hR.comp measurable_fst).prodMk measurable_snd) hp
    (show Measurable (fun x : (ℝ × Fld C) × Z => (x.1.1, x.2)) by fun_prop)

/-- Weighted field characters determine the joint law with arbitrary
marks. The total mass stays in the mark marginal. -/
theorem field_mark_product_of_char {U : Window} {Z : Type*} [MeasurableSpace Z]
    {μ : Measure (Fld U × Z)} [IsFiniteMeasure μ]
    {κ : Measure (Fld U)} [IsFiniteMeasure κ]
    (hchar : ∀ (φ : Test U) (S : Set Z), MeasurableSet S →
      (∫ x in Prod.snd ⁻¹' S, cis (x.1 φ) ∂μ) =
        (∫ T, cis (T φ) ∂κ) * (μ (Prod.snd ⁻¹' S)).toReal) :
    μ = κ.prod μ.snd := by
  have he (S : Set Z) (hS : MeasurableSet S) :
      (μ.restrict (Prod.snd ⁻¹' S)).map Prod.fst = μ (Prod.snd ⁻¹' S) • κ := by
    have : IsFiniteMeasure (μ (Prod.snd ⁻¹' S) • κ) :=
      ⟨by
        simp only [Measure.smul_apply, smul_eq_mul]
        exact ENNReal.mul_lt_top (measure_lt_top _ _) (measure_lt_top _ _)⟩
    apply fld_measure_eq_of_char
    intro φ
    have hcis : Measurable (fun T : Fld U => cis (T φ)) :=
      Lib.N27_1Fin.cis_cont.measurable.comp (measurable_distOn_apply φ)
    rw [integral_map measurable_fst.aemeasurable
      hcis.aestronglyMeasurable,
      integral_smul_measure, hchar φ S hS]
    simp only [smul_eq_mul, Complex.real_smul]
    exact mul_comm _ _
  apply Measure.ext_prod
  intro A S hA hS
  have hh := congrArg (fun ν : Measure (Fld U) => ν A) (he S hS)
  rw [Measure.map_apply measurable_fst hA,
    Measure.restrict_apply (measurable_fst hA), Measure.smul_apply, smul_eq_mul] at hh
  have hs : Prod.fst ⁻¹' A ∩ Prod.snd ⁻¹' S = A ×ˢ S := rfl
  rw [hs] at hh
  rw [Measure.prod_prod, Measure.snd_apply hS, hh, mul_comm]

/-- Locality of the counting kernel outside every compact fresh-domain
test forces independence from the entire Gaussian field, on every finite
expected-count window. No uniform bound on the kernel is required. -/
theorem gaussian_count_product_of_local_versions {U W : Window}
    (hU : ZBAdmissible U) (hWU : W ≤ U)
    {κ : Measure (Fld U)} [IsProbabilityMeasure κ]
    {m : ℂ → ℝ} (hm : LocallyIntegrableOn m (points U))
    (hH : InnerProductSpace.HarmonicOnNhd m (points W))
    (hκ : P201.Chars κ m W) (B : ℕ → Window)
    (hB : ∀ n, B n ≤ W) (hne : ∀ n, (points (B n)).Nonempty)
    (hex : ∀ S : Set ℂ, IsCompact S → S ⊆ points W →
      ∀ᶠ n in atTop, S ⊆ points (B n))
    {Z : Type*} [MeasurableSpace Z] (K : Kernel (Fld U) Z) [IsSFiniteKernel K]
    [IsFiniteMeasure (κ.compProd K)]
    (hlocal : ∀ n, ∃ C : Window, C ≤ U ∧ Disjoint (points C) (points (B n)) ∧
      ∃ L : Kernel (Fld C) Z, IsSFiniteKernel L ∧
        ∀ᵐ T ∂κ, K T = L (restrictField C T)) :
    κ.compProd K = κ.prod (κ.compProd K).snd := by
  apply field_mark_product_of_char
  intro φ S hS
  let Ψ : Z → ℂ := S.indicator (fun _ => 1)
  have hΨ : Measurable Ψ := measurable_const.indicator hS
  have hi : Integrable (fun x : Fld U × Z => Ψ x.2) (κ.compProd K) :=
    Integrable.of_bound (hΨ.comp measurable_snd).aestronglyMeasurable 1
      (ae_of_all _ fun x => by
        by_cases hx : x.2 ∈ S <;> simp [Ψ, hx])
  have hc := gaussian_count_character_of_local_versions hU hWU hm hH hκ B hB hne hex
    K hlocal φ hΨ hi
  have hp : (fun x : Fld U × Z => cis (x.1 φ) * Ψ x.2) =
      (Prod.snd ⁻¹' S).indicator (fun x : Fld U × Z => cis (x.1 φ)) := by
    funext x
    by_cases hx : x.2 ∈ S <;> simp [Ψ, hx]
  have hq : (fun x : Fld U × Z => Ψ x.2) =
      (Prod.snd ⁻¹' S).indicator (fun _ => (1 : ℂ)) := rfl
  rw [hp, hq, integral_indicator (measurable_snd hS),
    integral_indicator (measurable_snd hS), integral_const] at hc
  rw [hκ φ]
  change _ = charGaussian (∫ z, m z * φ z) (greenCov (points W) φ φ) * _
  simpa only [measureReal_def, Measure.restrict_apply_univ, smul_eq_mul,
    Complex.real_smul, mul_one] using hc

end CriticalFK.P208
