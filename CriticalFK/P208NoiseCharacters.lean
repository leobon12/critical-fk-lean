import CriticalFK.P208CharsNoise

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open LQGMetric
namespace CriticalFK.P208
open Lib.N22_1

/-- A product law for the noise gives an exact weighted character identity,
also for unnormalized measures. The weight may inspect the remainder. -/
theorem noise_product_character {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} [SFinite μ] {ξ : Measure Y} [SFinite ξ]
    {E : X → ℝ} {R : X → Y} (hE : Measurable E) (hR : Measurable R)
    {v : ℝ} (hv : 0 ≤ v)
    (hp : μ.map (fun x => (E x, R x)) = (gaussianReal 0 v.toNNReal).prod ξ)
    {r : Y → ℝ} (hr : Measurable r) {Ψ : Y → ℂ} (hΨ : Measurable Ψ) :
    (∫ x, cis (E x + r (R x)) * Ψ (R x) ∂μ) =
      charGaussian 0 v * ∫ x, cis (r (R x)) * Ψ (R x) ∂μ := by
  have hm : μ.map R = ξ := by
    have he := congrArg (Measure.map Prod.snd) hp
    rw [Measure.map_map measurable_snd (hE.prodMk hR), Measure.map_snd_prod,
      measure_univ, one_smul] at he
    exact he
  let F : Y → ℂ := fun y => cis (r y) * Ψ y
  have hF : Measurable F := (Lib.N27_1Fin.cis_cont.measurable.comp hr).mul hΨ
  have hg : Measurable (fun y : ℝ × Y => cis y.1 * F y.2) :=
    (Lib.N27_1Fin.cis_cont.measurable.comp measurable_fst).mul
      (hF.comp measurable_snd)
  have hc : (∫ t, cis t ∂gaussianReal 0 v.toNNReal) = charGaussian 0 v := by
    have he : (∫ t, cis t ∂gaussianReal 0 v.toNNReal) =
        charFun (gaussianReal 0 v.toNNReal) 1 := by
      rw [charFun_apply_real]
      simp [cis]
    rw [he, charFun_gaussianReal, Real.coe_toNNReal _ hv]
    simp [charGaussian]
  calc
    _ = ∫ y, cis y.1 * F y.2 ∂μ.map (fun x => (E x, R x)) := by
      rw [integral_map (hE.prodMk hR).aemeasurable hg.aestronglyMeasurable]
      apply integral_congr_ae
      exact ae_of_all _ fun x => by simp only [F, Lib.N21_2.cis_add, mul_assoc]
    _ = charGaussian 0 v * ∫ y, F y ∂ξ := by
      rw [hp, integral_prod_mul, hc]
    _ = _ := by rw [← hm, integral_map hR.aemeasurable hF.aestronglyMeasurable]

/-- Appending a collar count preserves the full character factorization,
with the same intrinsic readout used by every surrounding field law. -/
theorem chars_energyReader_count_character {U W B C : Window}
    (hU : ZBAdmissible U) (hWU : W ≤ U) (hBW : B ≤ W)
    (hBne : (points B).Nonempty) (hCU : C ≤ U)
    (hBC : Disjoint (points C) (points B))
    {κ : Measure (Fld U)} [IsProbabilityMeasure κ]
    {m : ℂ → ℝ} (hm : LocallyIntegrableOn m (points U))
    (hH : InnerProductSpace.HarmonicOnNhd m (points B))
    (hκ : P201.Chars κ m W) (φ : Test U)
    {Z : Type*} [MeasurableSpace Z] (K : Kernel (Fld C) Z) [IsSFiniteKernel K]
    {Ψ : (ℝ × Fld C) × Z → ℂ} (hΨ : Measurable Ψ) :
    let E := energyReader (U := U) B (ambientVector B φ)
    let R := fun x : Fld U × Z => ((x.1 φ - E x.1, restrictField C x.1), x.2)
    let μ := κ.compProd (K.comap (restrictField C) (P201.res_meas hCU))
    (∫ x, cis (x.1 φ) * Ψ (R x) ∂μ) =
      charGaussian 0 (greenCov (points B) φ φ) *
        ∫ x, cis (x.1 φ - E x.1) * Ψ (R x) ∂μ := by
  let E := energyReader (U := U) B (ambientVector B φ)
  let R := fun x : Fld U × Z => ((x.1 φ - E x.1, restrictField C x.1), x.2)
  have hE : Measurable E := measurable_energyReader _ _
  have hR : Measurable R :=
    (((measurable_distOn_apply φ).comp measurable_fst).sub
      (hE.comp measurable_fst)).prodMk
        ((P201.res_meas hCU).comp measurable_fst) |>.prodMk measurable_snd
  have he := noise_product_character (hE.comp measurable_fst) hR
    (Lib.N26_1Fin.greenCov_nonneg hU (hBW.trans hWU) φ)
    (chars_energyReader_count_product hU hWU hBW hBne hCU hBC hm hH hκ φ K)
    (measurable_fst.fst) hΨ
  have hc (a b : ℝ) : a + (b - a) = b := by ring
  simpa only [R, E, Function.comp_apply, hc] using he

end CriticalFK.P208
