import CriticalFK.F08Kernels

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace CriticalFK.F08

variable {X U Y Z : Type} [MeasurableSpace X] [MeasurableSpace U]
  [MeasurableSpace Y] [MeasurableSpace Z]

/-- Adding conditionally independent exterior randomness leaves the payload kernel unchanged. -/
theorem extend_compProd (ρ : Measure X) [SFinite ρ]
    (κ : Kernel X U) [IsMarkovKernel κ] (q : Kernel X Z) [IsMarkovKernel q] :
    extend (ρ ⊗ₘ κ) q = (ρ ⊗ₘ q) ⊗ₘ κ.comap Prod.fst measurable_fst := by
  have hm : Measurable (fun z : (X × U) × Z => ((z.1.1, z.2), z.1.2)) :=
    (measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd
  apply Measure.ext_of_lintegral
  intro f hf
  have hfm : Measurable (fun z : (X × U) × Z => f ((z.1.1, z.2), z.1.2)) := hf.comp hm
  rw [extend, lintegral_map hf hm, Measure.lintegral_compProd hfm,
    Measure.lintegral_compProd hfm.lintegral_kernel_prod_right',
    Measure.lintegral_compProd hf,
    Measure.lintegral_compProd hf.lintegral_kernel_prod_right']
  apply lintegral_congr
  intro x
  exact lintegral_lintegral_swap (μ := κ x) (ν := q x)
    (f := fun u z => f ((x, z), u))
    (show Measurable (fun a : U × Z => f ((x, a.2), a.1)) from
      hf.comp ((measurable_const.prodMk measurable_snd).prodMk measurable_fst)).aemeasurable

/-- The normalizing mass is positive and finite exactly when the tilted law is a probability. -/
theorem tilt_probability (ρ : Measure X) (w : X → ℝ≥0∞)
    (h0 : (∫⁻ x, w x ∂ρ) ≠ 0) (hfin : (∫⁻ x, w x ∂ρ) ≠ ∞) :
    IsProbabilityMeasure (tilt ρ w) := by
  constructor
  rw [tilt, Measure.smul_apply, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, smul_eq_mul, ENNReal.inv_mul_cancel h0 hfin]

/-- A density in the shared data changes only their marginal, including its normalization. -/
theorem tilt_compProd (ρ : Measure X) [SFinite ρ]
    (κ : Kernel X U) [IsMarkovKernel κ] (w : X → ℝ≥0∞) (hw : Measurable w)
    (hfin : (∫⁻ x, w x ∂ρ) ≠ ∞) :
    tilt (ρ ⊗ₘ κ) (fun z => w z.1) = (tilt ρ w) ⊗ₘ κ := by
  haveI : IsFiniteMeasure (ρ.withDensity w) := isFiniteMeasure_withDensity hfin
  have hm : ∫⁻ z, w z.1 ∂(ρ ⊗ₘ κ) = ∫⁻ x, w x ∂ρ := by
    rw [Measure.lintegral_compProd (show Measurable (fun z : X × U => w z.1) from hw.comp measurable_fst)]
    simp
  rw [tilt, hm, tilt, Measure.compProd_smul_left, Measure.withDensity_compProd hw]

/-- Integrate a family of pointwise disintegrations over any shared-parameter marginal. -/
theorem reveal_disintegration (ρ : Measure X) [SFinite ρ]
    (κ : Kernel X U) [IsMarkovKernel κ] (f : X × U → Y) (hf : Measurable f)
    (η : Kernel (X × Y) U) [IsMarkovKernel η]
    (hη : ∀ x, (κ x).map (fun u => (f (x, u), u)) =
      ((κ x).map (fun u => f (x, u))) ⊗ₘ
        η.comap (fun y => (x, y)) measurable_prodMk_left) :
    reveal (ρ ⊗ₘ κ) f = (reveal (ρ ⊗ₘ κ) f).fst ⊗ₘ η := by
  let K := readKernel κ f
  letI : IsMarkovKernel K := readKernel_markov κ f hf
  have hK : K.fst ⊗ₖ η = K := by
    ext x B hB
    have hm : Measurable (fun u => (f (x, u), u)) :=
      (hf.prodMk measurable_snd).comp measurable_prodMk_left
    have hfst : K.fst x = (κ x).map (fun u => f (x, u)) := by
      rw [Kernel.fst_apply, show K x = _ from readKernel_apply κ f hf x,
        Measure.map_map measurable_fst hm]
      rfl
    rw [Kernel.compProd_apply hB, hfst, show K x = _ from readKernel_apply κ f hf x,
      hη x, Measure.compProd_apply hB]
    rfl
  have hQ : (ρ ⊗ₘ κ).map (fun z => (z.1, f z, z.2)) = ρ ⊗ₘ K := by
    have hm : Measurable (fun z : X × U => (z.1, f z, z.2)) :=
      measurable_fst.prodMk (hf.prodMk measurable_snd)
    ext B hB
    rw [Measure.map_apply hm hB, Measure.compProd_apply (hm hB),
      Measure.compProd_apply hB]
    apply lintegral_congr
    intro x
    rw [show K x = _ from readKernel_apply κ f hf x,
      Measure.map_apply (show Measurable (fun u => (f (x, u), u)) from
        (hf.prodMk measurable_snd).comp measurable_prodMk_left) (measurable_prodMk_left hB)]
    rfl
  have hJ : reveal (ρ ⊗ₘ κ) f = (ρ ⊗ₘ K.fst) ⊗ₘ η := by
    rw [← Measure.compProd_assoc, hK, ← hQ,
      Measure.map_map MeasurableEquiv.prodAssoc.symm.measurable
        (measurable_fst.prodMk (hf.prodMk measurable_snd))]
    rfl
  rw [hJ, Measure.fst_compProd]

/-- A new encoding of the conditioning information is valid whenever it retains the
kernel. In particular this applies to mutually reconstructible tree/chart data. -/
theorem map_condition (ρ : Measure X) [SFinite ρ]
    (κ : Kernel X U) [IsMarkovKernel κ] (a : X → Y) (ha : Measurable a)
    (η : Kernel Y U) [IsMarkovKernel η] (hη : ∀ᵐ x ∂ρ, κ x = η (a x)) :
    (ρ ⊗ₘ κ).map (fun z => (a z.1, z.2)) = (ρ.map a) ⊗ₘ η := by
  have hm : Measurable (fun z : X × U => (a z.1, z.2)) :=
    (ha.comp measurable_fst).prodMk measurable_snd
  ext B hB
  rw [Measure.map_apply hm hB, Measure.compProd_apply (hm hB),
    Measure.compProd_apply hB, lintegral_map (Kernel.measurable_kernel_prodMk_left hB) ha]
  apply lintegral_congr_ae
  filter_upwards [hη] with x hx
  rw [hx]
  rfl

end CriticalFK.F08
