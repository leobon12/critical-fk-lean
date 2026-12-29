import CriticalFK.P191Couple
import LQGMetric.Papers.DFGPS.L2_17Core3B

/-! P655: lift couplings of countably encoded readouts, retaining all marks. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal Classical unitInterval
namespace CriticalFK.P655

variable {A : Type} [MeasurableSpace A] [StandardBorelSpace A]
variable {E F : Type} [MeasurableSpace E] [StandardBorelSpace E] [MeasurableSpace F] [StandardBorelSpace F]

/-- A sample with a prescribed value of a readout. -/
theorem fibre (μ : Measure E) [IsProbabilityMeasure μ] {a : E → A} (ha : Measurable a) :
    ∃ f : A × I → E, Measurable f ∧ ((μ.map a).prod (volume : Measure I)).map f = μ ∧
      ∀ᵐ z ∂(μ.map a).prod (volume : Measure I), a (f z) = z.1 := by
  have hm : Measurable fun x => (x, a x) := measurable_id.prodMk ha
  have hQ : IsProbabilityMeasure (μ.map fun x => (x, a x)) := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  obtain ⟨f, hf, h⟩ := P191.noise (Q := μ.map fun x => (x, a x))
  have e : (μ.map fun x => (x, a x)).map Prod.snd = μ.map a := by rw [Measure.map_map measurable_snd hm]; rfl
  rw [e] at h
  have hg : Measurable fun z : A × I => (f z.1 z.2, z.1) := (show Measurable fun z : A × I => f z.1 z.2 from hf).prodMk measurable_fst
  refine ⟨Function.uncurry f, hf, ?_, ?_⟩
  · have h1 := congrArg (Measure.map Prod.fst) h
    rw [Measure.map_map measurable_fst hg, Measure.map_map measurable_fst hm] at h1
    exact h1.trans Measure.map_id
  · have h2 : ∀ᵐ p ∂(μ.map fun x => (x, a x)), a p.1 = p.2 :=
      (ae_map_iff hm.aemeasurable (measurableSet_eq_fun (ha.comp measurable_fst) measurable_snd)).2 (.of_forall fun _ => rfl)
    rw [← h] at h2
    exact ae_of_ae_map hg.aemeasurable h2

/-- A coupling of the readouts lifts to a coupling of the samples. -/
theorem lift_coupling (μ : Measure E) [IsProbabilityMeasure μ] (ν : Measure F) [IsProbabilityMeasure ν] {a : E → A}
    {b : F → A} (ha : Measurable a) (hb : Measurable b) (R : Measure (A × A)) [IsProbabilityMeasure R]
    (h1 : R.map Prod.fst = μ.map a) (h2 : R.map Prod.snd = ν.map b) {C : Set (A × A)} (hC : MeasurableSet C) :
    ∃ Q : Measure (E × F), IsProbabilityMeasure Q ∧ Q.map Prod.fst = μ ∧ Q.map Prod.snd = ν ∧
      Q {z | (a z.1, b z.2) ∈ C} = R C := by
  obtain ⟨f, hf, f1, f2⟩ := fibre μ ha
  obtain ⟨g, hg, g1, g2⟩ := fibre ν hb
  let P := R.prod ((volume : Measure I).prod (volume : Measure I))
  let l : (A × A) × (I × I) → A × I := fun w => (w.1.1, w.2.1)
  let r : (A × A) × (I × I) → A × I := fun w => (w.1.2, w.2.2)
  have ml : Measurable l := measurable_fst.fst.prodMk measurable_snd.fst
  have mr : Measurable r := measurable_fst.snd.prodMk measurable_snd.snd
  have pl : P.map l = (μ.map a).prod volume := by
    have h := Measure.map_prod_map R ((volume : Measure I).prod (volume : Measure I)) (f := Prod.fst) (g := Prod.fst)
      measurable_fst measurable_fst
    rw [h1] at h
    refine Eq.trans ?_ (h.symm.trans ?_)
    · rfl
    · change (μ.map a).prod (Measure.fst _) = _
      rw [Measure.fst_prod]
  have pr : P.map r = (ν.map b).prod volume := by
    have h := Measure.map_prod_map R ((volume : Measure I).prod (volume : Measure I)) (f := Prod.snd) (g := Prod.snd)
      measurable_snd measurable_snd
    rw [h2] at h
    refine Eq.trans ?_ (h.symm.trans ?_)
    · rfl
    · change (ν.map b).prod (Measure.snd _) = _
      rw [Measure.snd_prod]
  have mq : Measurable fun w => (f (l w), g (r w)) := (hf.comp ml).prodMk (hg.comp mr)
  have hP : IsProbabilityMeasure P := inferInstance
  refine ⟨P.map fun w => (f (l w), g (r w)), (Measure.isProbabilityMeasure_map_iff mq.aemeasurable).2 hP, ?_, ?_, ?_⟩
  · rw [Measure.map_map measurable_fst mq]
    change P.map (f ∘ l) = μ
    rw [← Measure.map_map hf ml, pl, f1]
  · rw [Measure.map_map measurable_snd mq]
    change P.map (g ∘ r) = ν
    rw [← Measure.map_map hg mr, pr, g1]
  · have mC : MeasurableSet {z : E × F | (a z.1, b z.2) ∈ C} := ((ha.comp measurable_fst).prodMk (hb.comp measurable_snd)) hC
    rw [Measure.map_apply mq mC]
    rw [← pl] at f2
    rw [← pr] at g2
    have e1 := ae_of_ae_map ml.aemeasurable f2
    have e2 := ae_of_ae_map mr.aemeasurable g2
    have e3 : ((fun w => (f (l w), g (r w))) ⁻¹' {z : E × F | (a z.1, b z.2) ∈ C} : Set _) =ᵐ[P] Prod.fst ⁻¹' C := by
      filter_upwards [e1, e2] with w w1 w2
      refine propext (show (a (f (l w)), b (g (r w))) ∈ C ↔ w.1 ∈ C from ?_)
      rw [w1, w2]
    rw [measure_congr e3, ← Measure.map_apply measurable_fst hC]
    change (Measure.fst P) C = _
    rw [Measure.fst_prod]

end CriticalFK.P655

#print axioms CriticalFK.P655.lift_coupling
