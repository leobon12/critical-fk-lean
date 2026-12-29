import CriticalFK.F04StrongMarkov

/-! # Regrouping two independent pairs of independent variables. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace CriticalFK.F04.Independence

variable {A B C D : Type*} [MeasurableSpace A] [MeasurableSpace B]
  [MeasurableSpace C] [MeasurableSpace D]

lemma regroup_preserving (μA : Measure A) (μB : Measure B) (μC : Measure C) (μD : Measure D)
    [SFinite μA] [SFinite μB] [SFinite μC] [SFinite μD] :
    MeasurePreserving (fun p : (A × B) × (C × D) => ((p.1.1, p.2.1), (p.1.2, p.2.2)))
      ((μA.prod μB).prod (μC.prod μD)) ((μA.prod μC).prod (μB.prod μD)) := by
  have h1 := measurePreserving_prodAssoc μA μB (μC.prod μD)
  have h2 := (MeasurePreserving.id μA).prod (measurePreserving_prodAssoc μB μC μD).symm
  have h3 := (MeasurePreserving.id μA).prod
    ((Measure.measurePreserving_swap (μ := μB) (ν := μC)).prod (MeasurePreserving.id μD))
  have h4 := (MeasurePreserving.id μA).prod (measurePreserving_prodAssoc μC μB μD)
  have h5 := (measurePreserving_prodAssoc μA μC (μB.prod μD)).symm
  exact h5.comp (h4.comp (h3.comp (h2.comp h1)))

theorem regroup_independent {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → A} {g : Ω → B} {h : Ω → C} {k : Ω → D}
    (mf : Measurable f) (mg : Measurable g) (mh : Measurable h) (mk : Measurable k)
    (hfg : IndepFun f g P) (hhk : IndepFun h k P)
    (hp : IndepFun (fun ω => (f ω, g ω)) (fun ω => (h ω, k ω)) P) :
    IndepFun (fun ω => (f ω, h ω)) (fun ω => (g ω, k ω)) P := by
  have hf : HasLaw f (P.map f) P := hasLaw_map mf.aemeasurable
  have hg : HasLaw g (P.map g) P := hasLaw_map mg.aemeasurable
  have hh : HasLaw h (P.map h) P := hasLaw_map mh.aemeasurable
  have hk : HasLaw k (P.map k) P := hasLaw_map mk.aemeasurable
  haveI : IsProbabilityMeasure (P.map f) := hf.isProbabilityMeasure_iff.mp inferInstance
  haveI : IsProbabilityMeasure (P.map g) := hg.isProbabilityMeasure_iff.mp inferInstance
  haveI : IsProbabilityMeasure (P.map h) := hh.isProbabilityMeasure_iff.mp inferInstance
  haveI : IsProbabilityMeasure (P.map k) := hk.isProbabilityMeasure_iff.mp inferInstance
  have hfull := hp.hasLaw_prod (hfg.hasLaw_prod hf hg) (hhk.hasLaw_prod hh hk)
  have hregroup := (regroup_preserving (P.map f) (P.map g) (P.map h) (P.map k)).hasLaw.comp hfull
  have hfh : HasLaw (fun ω => (f ω, h ω)) ((P.map f).prod (P.map h)) P :=
    (hp.comp measurable_fst measurable_fst).hasLaw_prod hf hh
  have hgk : HasLaw (fun ω => (g ω, k ω)) ((P.map g).prod (P.map k)) P :=
    (hp.comp measurable_snd measurable_snd).hasLaw_prod hg hk
  exact (indepFun_iff_hasLaw_prodMk_prod hfh hgk).mpr hregroup

#print axioms regroup_independent

end CriticalFK.F04.Independence
