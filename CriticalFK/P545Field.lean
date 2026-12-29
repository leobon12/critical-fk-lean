import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.MeasureTheory.Measure.WithDensityFinite

/-! P545: an extra variable J is drawn by a kernel from a target t; laws and densities of (t,J,profiles). General types. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace CriticalFK.P545

section
variable {A T J P : Type*} [MeasurableSpace A] [MeasurableSpace T] [MeasurableSpace J] [MeasurableSpace P]

/-- J is added to a law of (target, profiles) by a kernel which reads the target. -/
def addField (K : Kernel T J) (m : Measure (T × P)) : Measure ((T × J) × P) :=
  (m ⊗ₘ K.comap Prod.fst measurable_fst).map fun p => ((p.1.1,p.2),p.1.2)

theorem arrange_measurable : Measurable fun p : (T × P) × J => ((p.1.1,p.2),p.1.2) := by fun_prop

theorem addField_map (K : Kernel T J) [IsSFiniteKernel K] (μ : Measure A) [SFinite μ]
    {t : A → T} {p : A → P} (ht : Measurable t) (hp : Measurable p) :
    (μ ⊗ₘ K.comap t ht).map (fun s => ((t s.1,s.2),p s.1)) = addField K (μ.map fun a => (t a,p a)) := by
  have hm : Measurable fun s : A × J => ((t s.1,s.2),p s.1) := by fun_prop
  ext S hS
  rw [addField, Measure.map_apply hm hS, Measure.map_apply arrange_measurable hS, Measure.compProd_apply (hm hS),
    Measure.compProd_apply (arrange_measurable hS),
    lintegral_map (Kernel.measurable_kernel_prodMk_left (arrange_measurable hS)) (ht.prodMk hp)]
  rfl

theorem addField_withDensity (K : Kernel T J) [IsSFiniteKernel K] (m : Measure (T × P)) [SFinite m]
    {w : T → ℝ≥0∞} (hw : Measurable w) (hsf : SFinite (m.withDensity fun v => w v.1)) :
    addField K (m.withDensity fun v => w v.1) = (addField K m).withDensity fun q => w q.1.1 := by
  have hw1 : Measurable fun v : T × P => w v.1 := hw.comp measurable_fst
  have hw2 : Measurable fun q : (T × J) × P => w q.1.1 := hw.comp measurable_fst.fst
  ext S hS
  have hA := (arrange_measurable (T := T) (J := J) (P := P)) hS
  rw [addField, Measure.map_apply arrange_measurable hS, Measure.compProd_apply hA,
    lintegral_withDensity_eq_lintegral_mul _ hw1 (Kernel.measurable_kernel_prodMk_left hA), withDensity_apply _ hS,
    ← lintegral_indicator hS, addField, lintegral_map (hw2.indicator hS) arrange_measurable,
    Measure.lintegral_compProd (f := fun p : (T × P) × J =>
      S.indicator (fun q : (T × J) × P => w q.1.1) ((p.1.1,p.2),p.1.2)) ((hw2.indicator hS).comp arrange_measurable)]
  refine lintegral_congr fun v => ?_
  have h2 : (fun j => S.indicator (fun q : (T × J) × P => w q.1.1) ((v.1,j),v.2)) =
      {j : J | ((v.1,j),v.2) ∈ S}.indicator fun _ => w v.1 := by
    funext j
    by_cases h : ((v.1,j),v.2) ∈ S <;> simp [indicator, h]
  have hs : MeasurableSet {j : J | ((v.1,j),v.2) ∈ S} :=
    (by fun_prop : Measurable fun j : J => ((v.1,j),v.2)) hS
  change w v.1 * _ = ∫⁻ j, S.indicator (fun q : (T × J) × P => w q.1.1) ((v.1,j),v.2) ∂_
  rw [h2, lintegral_indicator_const hs]
  rfl

end
end CriticalFK.P545
