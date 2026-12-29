import Mathlib.Probability.Independence.InfinitePi

noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
namespace CriticalFK.P223

theorem infinitePi_zip {ι A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : ι → Measure A) (ν : ι → Measure B)
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] :
    ((Measure.infinitePi μ).prod (Measure.infinitePi ν)).map
      (fun p i => (p.1 i, p.2 i)) = Measure.infinitePi (fun i => (μ i).prod (ν i)) := by
  refine (Measure.isProjectiveLimit_infinitePi (fun i => (μ i).prod (ν i))).unique ?_ |>.symm
  intro F
  have he : (fun p : (ι → A) × (ι → B) => F.restrict (fun i => (p.1 i, p.2 i))) =
      (MeasurableEquiv.arrowProdEquivProdArrow A B F).symm ∘
        Prod.map F.restrict F.restrict := rfl
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  change (Measure.map (fun p : (ι → A) × (ι → B) => F.restrict (fun i => (p.1 i, p.2 i)))
    ((Measure.infinitePi μ).prod (Measure.infinitePi ν))) = _
  rw [he, ← Measure.map_map (by fun_prop) (by fun_prop),
    ← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
    Measure.infinitePi_map_restrict, Measure.infinitePi_map_restrict]
  exact (measurePreserving_arrowProdEquivProdArrow A B F
    (fun i => μ i) (fun i => ν i)).symm.map_eq

theorem infinitePi_zip_three {ι A B C : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    (μ : ι → Measure A) (ν : ι → Measure B) (ρ : ι → Measure C)
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]
    [∀ i, IsProbabilityMeasure (ρ i)] :
    ((Measure.infinitePi μ).prod ((Measure.infinitePi ν).prod (Measure.infinitePi ρ))).map
      (fun p i => (p.1 i, p.2.1 i, p.2.2 i)) =
        Measure.infinitePi (fun i => (μ i).prod ((ν i).prod (ρ i))) := by
  have he : (fun p : (ι → A) × (ι → B) × (ι → C) => fun i =>
      (p.1 i, p.2.1 i, p.2.2 i)) =
      (fun p : (ι → A) × (ι → B × C) => fun i => (p.1 i, p.2 i)) ∘
        Prod.map id (fun p : (ι → B) × (ι → C) => fun i => (p.1 i, p.2 i)) := rfl
  rw [he, ← Measure.map_map (by fun_prop) (by fun_prop),
    ← Measure.map_prod_map _ _ measurable_id (by fun_prop), Measure.map_id,
    infinitePi_zip, infinitePi_zip]

end CriticalFK.P223
