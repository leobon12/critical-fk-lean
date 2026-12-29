import CriticalFK.P659Factor
import CriticalFK.P659Bit

/-! P659: measurable graph couplings and the order of the three independent factors. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P659
open I01 S48

theorem graph_embedding {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableEq B] {f : A → B} (hf : Measurable f) :
    MeasurableEmbedding (fun a => (a,f a)) := by
  apply MeasurableEmbedding.of_measurable_inverse (g:=Prod.fst)
    (measurable_id.prodMk hf) ?_ measurable_fst (fun _ => rfl)
  have he : Set.range (fun a => (a,f a))={v : A × B | f v.1=v.2} := by
    ext v
    exact ⟨fun ⟨a,ha⟩ => by cases ha; rfl,fun h => ⟨v.1,Prod.ext rfl h⟩⟩
  change MeasurableSet (Set.range (fun a => (a,f a)))
  rw [he]
  exact measurableSet_eq_fun (hf.comp measurable_fst) measurable_snd

theorem swap_first_two {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
    (μ : Measure A) (ν : Measure B) (ρ : Measure C) [SFinite μ] [SFinite ν] [SFinite ρ] :
    (μ.prod (ν.prod ρ)).map (fun v => (v.2.1,v.1,v.2.2))=ν.prod (μ.prod ρ) := by
  let a : ((A × B) × C) ≃ᵐ (A × B × C) := MeasurableEquiv.prodAssoc
  let b : ((B × A) × C) ≃ᵐ (B × A × C) := MeasurableEquiv.prodAssoc
  calc
    _ = (((μ.prod ν).prod ρ).map a).map (fun v => (v.2.1,v.1,v.2.2)) := by
      rw [Measure.prodAssoc_prod]
    _ = (((μ.prod ν).prod ρ).map (Prod.map Prod.swap id)).map b := by
      rw [Measure.map_map (measurable_snd.fst.prodMk (measurable_fst.prodMk measurable_snd.snd)) a.measurable,
        Measure.map_map b.measurable (measurable_swap.prodMap measurable_id)]
      rfl
    _ = ((ν.prod μ).prod ρ).map b := by
      rw [← Measure.map_prod_map _ _ measurable_swap measurable_id,Measure.prod_swap,Measure.map_id]
    _ = _ := Measure.prodAssoc_prod

theorem fairBit_probability : IsProbabilityMeasure fairBit := by
  letI : IsProbabilityMeasure seedsLaw := seeds_probability
  rw [← loopSign_law 0]
  exact (Measure.isProbabilityMeasure_map_iff (loopSign_measurable 0).aemeasurable).2 inferInstance

#print axioms swap_first_two
end CriticalFK.P659
