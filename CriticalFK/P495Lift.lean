import CriticalFK.P191Couple
import CriticalFK.P192Push

/-! P495: lifting a coupling through its right marginal, without a measurable goodness event. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal Classical unitInterval
namespace CriticalFK.P495

variable {E F G : Type} [MeasurableSpace E] [StandardBorelSpace E]
  [MeasurableSpace F] [MeasurableSpace G]

/-- Keep the complete first coordinate while replacing an observation by a sample with that observation.
The equality of joint laws also transfers arbitrary almost sure properties in the reverse direction. -/
theorem lift_right {Q : Measure (E × F)} [IsProbabilityMeasure Q]
    {J : Measure G} [IsProbabilityMeasure J] {g : G → F} (hg : Measurable g)
    (hlaw : J.map g = Q.map Prod.snd) :
    ∃ R : Measure (E × G), IsProbabilityMeasure R ∧
      R.map Prod.fst = Q.map Prod.fst ∧ R.map Prod.snd = J ∧
      R.map (Prod.map id g) = Q := by
  obtain ⟨f, hf, hnoise⟩ := P191.noise (Q := Q)
  let Φ : G × I → E × G := fun z => (f (g z.1) z.2, z.1)
  have hΦ : Measurable Φ :=
    (hf.comp ((hg.comp measurable_fst).prodMk measurable_snd)).prodMk measurable_fst
  let R := (J.prod (volume : Measure I)).map Φ
  have hR : IsProbabilityMeasure R :=
    (Measure.isProbabilityMeasure_map_iff hΦ.aemeasurable).2 inferInstance
  have hmap : R.map (Prod.map id g) = Q := by
    have hread : Measurable (fun z : F × I => (f z.1 z.2, z.1)) := hf.prodMk measurable_fst
    rw [show R = (J.prod (volume : Measure I)).map Φ from rfl,
      Measure.map_map (measurable_id.prodMap hg) hΦ]
    rw [← hnoise, ← hlaw, ← Measure.map_id (μ := (volume : Measure I)),
      Measure.map_prod_map J volume hg measurable_id, Measure.map_map hread (hg.prodMap measurable_id)]
    rw [Measure.map_id]
    rfl
  refine ⟨R, hR, ?_, ?_, hmap⟩
  · have h := congrArg (Measure.map Prod.fst) hmap
    rw [Measure.map_map measurable_fst (measurable_id.prodMap hg)] at h
    exact h
  · change ((J.prod (volume : Measure I)).map Φ).map Prod.snd = J
    rw [Measure.map_map measurable_snd hΦ]
    change (J.prod (volume : Measure I)).map Prod.fst = J
    rw [Measure.map_fst_prod, measure_univ, one_smul]

/-- No measurability of `P` is required: the joint-law identity pulls back its measurable null cover. -/
theorem lift_right_ae {Q : Measure (E × F)} [IsProbabilityMeasure Q]
    {J : Measure G} [IsProbabilityMeasure J] {g : G → F} (hg : Measurable g)
    (hlaw : J.map g = Q.map Prod.snd) {P : E → F → Prop}
    (hP : ∀ᵐ z ∂Q, P z.1 z.2) :
    ∃ R : Measure (E × G), IsProbabilityMeasure R ∧
      R.map Prod.fst = Q.map Prod.fst ∧ R.map Prod.snd = J ∧
      ∀ᵐ z ∂R, P z.1 (g z.2) := by
  obtain ⟨R, hR, h₁, h₂, h₃⟩ := lift_right hg hlaw
  refine ⟨R, hR, h₁, h₂, ?_⟩
  apply ae_of_ae_map (measurable_id.prodMap hg).aemeasurable
    (p := fun z : E × F => P z.1 z.2)
  rwa [h₃]

#print axioms lift_right
#print axioms lift_right_ae
end CriticalFK.P495
