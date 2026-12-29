import CriticalFK.P208NoiseDisintegrate

noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace CriticalFK.P208

/-- Add a measurable mark that may depend on the field and the counted
object. The original count, including its total mass, is retained. -/
def markCount {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] (K : Kernel X Y) {g : X × Y → Z}
    (_hg : Measurable g) : Kernel X (Y × Z) :=
  (Kernel.id.prod K).map (fun x => (x.2, g x))

instance markCount_sfinite {X Y Z : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (K : Kernel X Y) [IsSFiniteKernel K] {g : X × Y → Z} (hg : Measurable g) :
    IsSFiniteKernel (markCount K hg) := by unfold markCount; infer_instance

theorem markCount_apply {X Y Z : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (K : Kernel X Y) [IsSFiniteKernel K] {g : X × Y → Z} (hg : Measurable g) (x : X) :
    markCount K hg x = (K x).map (fun y => (y, g (x, y))) := by
  rw [markCount, Kernel.map_apply _ (measurable_snd.prodMk hg),
    Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod,
    Measure.map_map (measurable_snd.prodMk hg) measurable_prodMk_left]
  rfl

instance markCount_finite {X Y Z : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (K : Kernel X Y) [IsSFiniteKernel K] {g : X × Y → Z} (hg : Measurable g)
    (x : X) [IsFiniteMeasure (K x)] : IsFiniteMeasure (markCount K hg x) := by
  rw [markCount_apply]
  infer_instance

/-- Marking is a measurable map of the actual joint experiment. -/
theorem compProd_markCount {X Y Z : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (μ : Measure X) [SFinite μ] (K : Kernel X Y) [IsSFiniteKernel K]
    {g : X × Y → Z} (hg : Measurable g) :
    μ.compProd (markCount K hg) =
      (μ.compProd K).map (fun x => (x.1, (x.2, g x))) := by
  apply Measure.ext_of_lintegral
  intro f hf
  rw [Measure.lintegral_compProd hf,
    lintegral_map hf (measurable_fst.prodMk (measurable_snd.prodMk hg))]
  have hc := Measure.lintegral_compProd (μ := μ) (κ := K)
    (hf.comp (measurable_fst.prodMk (measurable_snd.prodMk hg)))
  simp only [Function.comp_def] at hc
  rw [hc]
  apply lintegral_congr
  intro x
  rw [markCount_apply]
  exact lintegral_map (hf.comp measurable_prodMk_left)
    (measurable_id.prodMk (hg.comp measurable_prodMk_left))

theorem markCount_finite_expected {X Y Z : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (μ : Measure X) [SFinite μ] (K : Kernel X Y) [IsSFiniteKernel K]
    [IsFiniteMeasure (μ.compProd K)] {g : X × Y → Z} (hg : Measurable g) :
    IsFiniteMeasure (μ.compProd (markCount K hg)) := by
  rw [compProd_markCount]
  infer_instance

/-- A locally read mark preserves a local count identity. Its agreement
is required under the counted joint law, not merely under the field law. -/
theorem markCount_local_restrict {X A Y Z : Type*}
    [MeasurableSpace X] [MeasurableSpace A]
    [MeasurableSpace Y] [MeasurableSpace Z]
    (μ : Measure X) [SFinite μ] (K : Kernel X Y) [IsSFiniteKernel K]
    (L : Kernel A Y) [IsSFiniteKernel L] {r : X → A}
    {V : Set Y} (hV : MeasurableSet V)
    {g : X × Y → Z} (hg : Measurable g)
    {h : A × Y → Z} (hh : Measurable h)
    (hloc : ∀ᵐ x ∂μ, (K x).restrict V = L (r x))
    (hmark : ∀ᵐ x ∂(μ.compProd K).restrict (Prod.snd ⁻¹' V),
      g x = h (r x.1, x.2)) :
    ∀ᵐ x ∂μ, ((markCount K hg).restrict (measurable_fst hV)) x =
      markCount L hh (r x) := by
  rw [← compProd_restrict_right μ K hV] at hmark
  filter_upwards [hloc, Measure.ae_ae_of_ae_compProd hmark] with x hx hm
  change ((markCount K hg) x).restrict (Prod.fst ⁻¹' V) = _
  rw [markCount_apply]
  calc
    _ = ((K x).restrict V).map (fun y => (y, g (x, y))) :=
      Measure.restrict_map (measurable_id.prodMk (hg.comp measurable_prodMk_left))
        (measurable_fst hV)
    _ = ((K x).restrict V).map (fun y => (y, h (r x, y))) :=
      Measure.map_congr (hm.mono fun y hy => congrArg (Prod.mk y) hy)
    _ = (L (r x)).map (fun y => (y, h (r x, y))) := by rw [hx]
    _ = _ := (markCount_apply L hh (r x)).symm

end CriticalFK.P208
