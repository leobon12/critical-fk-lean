import CriticalFK.P209Star
import CriticalFK.P200Field
import Mathlib.Probability.Kernel.Representation

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint LQGMetric
open scoped ENNReal
namespace CriticalFK.P208
open S10

theorem localField_measurable (U : Window) : Measurable (localField U) :=
  ((P200.D6_1a_of).2.2.2.2.2.2.2.1 U).1

/-- Almost-everywhere measurable sections, without a topology on the target. -/
theorem aemeasurable_sections_right {X Y Z : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {μ : Measure X} [SFinite μ] {ν : Measure Y} [SFinite ν]
    {f : X × Y → Z} (hf : AEMeasurable f (μ.prod ν)) :
    ∀ᵐ y ∂ν, AEMeasurable (fun x => f (x, y)) μ := by
  have h := hf.prod_swap
  filter_upwards [Measure.ae_ae_of_ae_prod h.ae_eq_mk] with y hy
  refine ((h.measurable_mk.comp (measurable_prodMk_left (x := y))).aemeasurable).congr ?_
  filter_upwards [hy] with x hx using hx.symm

/-- The compact Markov estimate survives an independent observation seed.
The seed is retained, and the observation must be invariant when the
field in the tested interior is replaced. -/
theorem seeded_exterior_bound {Z : Type*} [MeasurableSpace Z]
    (ν : Measure Z) [IsFiniteMeasure ν] {B U : Window} (hB : ZBAdmissible B)
    (hBU : Disjoint (closure (points B)) (points U)) (hU : (points U).Nonempty)
    {F : AuxiliaryField × Z → ℂ} {ℓ : AuxiliaryField × Z → PlaneField}
    (hF : AEStronglyMeasurable F (auxiliaryLaw.prod ν))
    (hℓ : AEMeasurable ℓ (auxiliaryLaw.prod ν))
    {C : ℝ} (hC : ∀ᵐ x ∂auxiliaryLaw.prod ν, ‖F x‖ ≤ C)
    {G : Set (AuxiliaryField × Z)} (hG : ∀ᵐ x ∂auxiliaryLaw.prod ν, x ∈ G)
    (hlift : ∀ x ∈ G, F x ≠ 0 → reduceField commonPeriod (ℓ x) = x.1)
    (hloc : ∀ z J J', (J, z) ∈ G → (J', z) ∈ G →
      localField U J = localField U J' → F (J, z) = F (J', z) ∧
        (F (J, z) ≠ 0 → ∀ χ : PlaneTest, tsupport χ ⊆ points U →
          ℓ (J, z) χ = ℓ (J', z) χ))
    (φ : PlaneTest) :
    ‖∫ x, F x * cis (ℓ x φ) ∂auxiliaryLaw.prod ν‖ ≤
      Real.exp (-(P209.cutVar B φ) / 2) * ∫ x, ‖F x‖ ∂auxiliaryLaw.prod ν := by
  have hCs : ∀ᵐ z ∂ν, ∀ᵐ J ∂auxiliaryLaw, ‖F (J, z)‖ ≤ C :=
    Measure.ae_ae_of_ae_prod
      (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hC)
  have hGs : ∀ᵐ z ∂ν, ∀ᵐ J ∂auxiliaryLaw, (J, z) ∈ G :=
    Measure.ae_ae_of_ae_prod
      (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hG)
  have hbound : ∀ᵐ z ∂ν,
      ‖∫ J, F (J, z) * cis (ℓ (J, z) φ) ∂auxiliaryLaw‖ ≤
        Real.exp (-(P209.cutVar B φ) / 2) * ∫ J, ‖F (J, z)‖ ∂auxiliaryLaw := by
    filter_upwards [hF.prodMk_right, aemeasurable_sections_right hℓ, hCs, hGs]
      with z hFz hℓz hCz hGz
    exact P209.exterior_bound hB hBU hU hFz hℓz hCz hGz
      (fun J hJ => hlift (J, z) hJ) (fun J hJ J' hJ' => hloc z J J' hJ hJ') φ
  have hZ : AEStronglyMeasurable (fun x => F x * cis (ℓ x φ)) (auxiliaryLaw.prod ν) :=
    hF.mul (P209.measurable_cis.comp_aemeasurable
      ((GFFInv.measurable_pair φ).comp_aemeasurable hℓ)).aestronglyMeasurable
  have iZ : Integrable (fun x => F x * cis (ℓ x φ)) (auxiliaryLaw.prod ν) := by
    refine Integrable.of_bound hZ C ?_
    filter_upwards [hC] with x hx
    rwa [norm_mul, P209.norm_cis, mul_one]
  have iF := (Integrable.of_bound hF C hC).norm
  rw [integral_prod_symm _ iZ, integral_prod_symm _ iF, ← integral_const_mul]
  exact (norm_integral_le_integral_norm _).trans
    (integral_mono_ae iZ.integral_prod_right.norm
      (iF.integral_prod_right.const_mul _) hbound)

/-- Realizing a kernel with a uniform seed realizes its entire joint law. -/
theorem sampled_kernel_joint {X Y Z : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (μ : Measure X) [SFinite μ] (κ : Kernel Y Z) [IsSFiniteKernel κ]
    (R : X → Y) (hR : Measurable R)
    {f : Y → unitInterval → Z} (hf : Measurable (Function.uncurry f))
    (hκ : ∀ y, volume.map (f y) = κ y) :
    (μ.prod volume).map (fun x : X × unitInterval => (x.1, f (R x.1) x.2)) =
      μ.compProd (κ.comap R hR) := by
  have hm : Measurable fun x : X × unitInterval => (x.1, f (R x.1) x.2) :=
    measurable_fst.prodMk (hf.comp ((hR.comp measurable_fst).prodMk measurable_snd))
  apply Measure.ext_of_lintegral
  intro H hH
  rw [lintegral_map hH hm]
  calc
    _ = ∫⁻ x, ∫⁻ u, H (x, f (R x) u) ∂volume ∂μ :=
      lintegral_prod _ (hH.comp hm).aemeasurable
    _ = ∫⁻ x, ∫⁻ z, H (x, z) ∂κ (R x) ∂μ := by
      apply lintegral_congr
      intro x
      rw [← hκ]
      exact (lintegral_map (hH.comp (measurable_prodMk_left (x := x)))
        (hf.comp (measurable_prodMk_left (x := R x)))).symm
    _ = _ := (Measure.lintegral_compProd (μ := μ) (κ := κ.comap R hR) hH).symm

/-- The Markov estimate for a genuine local random observation. It does
not require the observation to be a deterministic function of the field. -/
theorem local_kernel_exterior_bound {Z : Type*} [MeasurableSpace Z]
    [StandardBorelSpace Z] [Nonempty Z]
    {B U : Window} (hB : ZBAdmissible B)
    (hBU : Disjoint (closure (points B)) (points U)) (hU : (points U).Nonempty)
    (κ : Kernel (LocalAuxiliaryField U) Z) [IsMarkovKernel κ]
    {F : AuxiliaryField × Z → ℂ} {ℓ : AuxiliaryField × Z → PlaneField}
    (hF : AEStronglyMeasurable F
      (auxiliaryLaw.compProd (κ.comap (localField U) (localField_measurable U))))
    (hℓ : AEMeasurable ℓ
      (auxiliaryLaw.compProd (κ.comap (localField U) (localField_measurable U))))
    {C : ℝ} (hC : ∀ᵐ x ∂auxiliaryLaw.compProd
      (κ.comap (localField U) (localField_measurable U)), ‖F x‖ ≤ C)
    {G : Set (AuxiliaryField × Z)} (hG : ∀ᵐ x ∂auxiliaryLaw.compProd
      (κ.comap (localField U) (localField_measurable U)), x ∈ G)
    (hlift : ∀ x ∈ G, F x ≠ 0 → reduceField commonPeriod (ℓ x) = x.1)
    (hloc : ∀ z J J', (J, z) ∈ G → (J', z) ∈ G →
      localField U J = localField U J' → F (J, z) = F (J', z) ∧
        (F (J, z) ≠ 0 → ∀ χ : PlaneTest, tsupport χ ⊆ points U →
          ℓ (J, z) χ = ℓ (J', z) χ))
    (φ : PlaneTest) :
    ‖∫ x, F x * cis (ℓ x φ) ∂auxiliaryLaw.compProd
      (κ.comap (localField U) (localField_measurable U))‖ ≤
      Real.exp (-(P209.cutVar B φ) / 2) * ∫ x, ‖F x‖ ∂auxiliaryLaw.compProd
        (κ.comap (localField U) (localField_measurable U)) := by
  obtain ⟨f, hf, hκ⟩ := κ.exists_measurable_map_eq_unitInterval
  let T : AuxiliaryField × unitInterval → AuxiliaryField × Z :=
    fun x => (x.1, f (localField U x.1) x.2)
  have hm : Measurable T := measurable_fst.prodMk
    (hf.comp (((localField_measurable U).comp measurable_fst).prodMk measurable_snd))
  have hp : MeasurePreserving T (auxiliaryLaw.prod volume)
      (auxiliaryLaw.compProd (κ.comap (localField U) (localField_measurable U))) :=
    ⟨hm, sampled_kernel_joint _ _ _ (localField_measurable U) hf hκ⟩
  have h := seeded_exterior_bound (volume : Measure unitInterval) hB hBU hU
    (hF.comp_measurePreserving hp) (hℓ.comp_quasiMeasurePreserving hp.quasiMeasurePreserving)
    (hp.quasiMeasurePreserving.ae hC) (hp.quasiMeasurePreserving.ae hG)
    (fun x hx => hlift (T x) hx)
    (fun u J J' hJ hJ' he => by
      change (J, f (localField U J) u) ∈ G at hJ
      change (J', f (localField U J') u) ∈ G at hJ'
      have hsame := hloc (f (localField U J') u) J J'
        (by simpa only [he] using hJ) hJ' he
      simpa only [Function.comp_apply, T, he] using hsame) φ
  have hZ : AEStronglyMeasurable (fun x => F x * cis (ℓ x φ))
      (auxiliaryLaw.compProd (κ.comap (localField U) (localField_measurable U))) :=
    hF.mul (P209.measurable_cis.comp_aemeasurable
      ((GFFInv.measurable_pair φ).comp_aemeasurable hℓ)).aestronglyMeasurable
  rw [← hp.map_eq, integral_map hm.aemeasurable (by rw [hp.map_eq]; exact hZ),
    integral_map hm.aemeasurable (by rw [hp.map_eq]; exact hF.norm)]
  exact h

end CriticalFK.P208
