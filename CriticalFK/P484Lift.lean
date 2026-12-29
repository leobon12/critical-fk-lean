import CriticalFK.P191Couple
import LQGMetric.Papers.DFGPS.L2_17Core3B

/-! P484: two random variables whose laws are nearly the same can be coupled so that they are close. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal Classical unitInterval
namespace CriticalFK.P484

variable {E F : Type} [MeasurableSpace E] [StandardBorelSpace E] [MeasurableSpace F] [StandardBorelSpace F]

/-- A sample with a prescribed value of a readout. -/
theorem fibre (μ : Measure E) [IsProbabilityMeasure μ] {a : E → ℝ} (ha : Measurable a) :
    ∃ f : ℝ × I → E, Measurable f ∧ ((μ.map a).prod (volume : Measure I)).map f = μ ∧
      ∀ᵐ z ∂(μ.map a).prod (volume : Measure I), a (f z) = z.1 := by
  have hm : Measurable fun x => (x, a x) := measurable_id.prodMk ha
  have hQ : IsProbabilityMeasure (μ.map fun x => (x, a x)) := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  obtain ⟨f, hf, h⟩ := P191.noise (Q := μ.map fun x => (x, a x))
  have e : (μ.map fun x => (x, a x)).map Prod.snd = μ.map a := by rw [Measure.map_map measurable_snd hm]; rfl
  rw [e] at h
  have hg : Measurable fun z : ℝ × I => (f z.1 z.2, z.1) := (show Measurable fun z : ℝ × I => f z.1 z.2 from hf).prodMk measurable_fst
  refine ⟨Function.uncurry f, hf, ?_, ?_⟩
  · have h1 := congrArg (Measure.map Prod.fst) h
    rw [Measure.map_map measurable_fst hg, Measure.map_map measurable_fst hm] at h1
    exact h1.trans Measure.map_id
  · have h2 : ∀ᵐ p ∂(μ.map fun x => (x, a x)), a p.1 = p.2 :=
      (ae_map_iff hm.aemeasurable (measurableSet_eq_fun (ha.comp measurable_fst) measurable_snd)).2 (.of_forall fun _ => rfl)
    rw [← h] at h2
    exact ae_of_ae_map hg.aemeasurable h2

/-- A coupling of the readouts lifts to a coupling of the samples. -/
theorem lift_coupling (μ : Measure E) [IsProbabilityMeasure μ] (ν : Measure F) [IsProbabilityMeasure ν] {a : E → ℝ}
    {b : F → ℝ} (ha : Measurable a) (hb : Measurable b) (R : Measure (ℝ × ℝ)) [IsProbabilityMeasure R]
    (h1 : R.map Prod.fst = μ.map a) (h2 : R.map Prod.snd = ν.map b) {C : Set (ℝ × ℝ)} (hC : MeasurableSet C) :
    ∃ Q : Measure (E × F), IsProbabilityMeasure Q ∧ Q.map Prod.fst = μ ∧ Q.map Prod.snd = ν ∧
      Q {z | (a z.1, b z.2) ∈ C} = R C := by
  obtain ⟨f, hf, f1, f2⟩ := fibre μ ha
  obtain ⟨g, hg, g1, g2⟩ := fibre ν hb
  let P := R.prod ((volume : Measure I).prod (volume : Measure I))
  let l : (ℝ × ℝ) × (I × I) → ℝ × I := fun w => (w.1.1, w.2.1)
  let r : (ℝ × ℝ) × (I × I) → ℝ × I := fun w => (w.1.2, w.2.2)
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

/-- **Coupling from convergence in law** of real readouts. -/
theorem couple_readouts {μ : ℕ → Measure E} [∀ n, IsProbabilityMeasure (μ n)] {ν : Measure F} [IsProbabilityMeasure ν]
    {a : E → ℝ} {b : F → ℝ} (ha : Measurable a) (hb : Measurable b)
    (h : ∀ φ : BoundedContinuousFunction ℝ ℝ, Tendsto (fun n => ∫ x, φ x ∂(μ n).map a) atTop (𝓝 (∫ x, φ x ∂ν.map b)))
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) : ∀ᶠ n in atTop, ∃ Q : Measure (E × F), IsProbabilityMeasure Q ∧
      Q.map Prod.fst = μ n ∧ Q.map Prod.snd = ν ∧ Q {z | ε ≤ |a z.1 - b z.2|} ≤ ENNReal.ofReal δ := by
  let M : ℕ → ProbabilityMeasure ℝ := fun n =>
    ⟨(μ n).map a, (Measure.isProbabilityMeasure_map_iff ha.aemeasurable).2 inferInstance⟩
  let N : ProbabilityMeasure ℝ := ⟨ν.map b, (Measure.isProbabilityMeasure_map_iff hb.aemeasurable).2 inferInstance⟩
  have hT : Tendsto M atTop (𝓝 N) := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 h
  obtain ⟨W, _, -, P, hP, Y, Z, hY, hZ, lY, lZ, hlim⟩ := LQGMetric.DFGPS.L217.exists_skorokhod_representation_sb hT
  have hm := tendstoInMeasure_of_tendsto_ae (μ := P) (fun n => (hY n).aestronglyMeasurable) (.of_forall hlim)
  have h1 := (tendstoInMeasure_iff_dist.1 hm ε hε).eventually_le_const (ENNReal.ofReal_pos.2 hδ)
  filter_upwards [h1] with n hn
  have mp : Measurable fun w => (Y n w, Z w) := (hY n).prodMk hZ
  have : IsProbabilityMeasure (P.map fun w => (Y n w, Z w)) := (Measure.isProbabilityMeasure_map_iff mp.aemeasurable).2 hP
  have hC : MeasurableSet {p : ℝ × ℝ | ε ≤ |p.1 - p.2|} :=
    measurableSet_le measurable_const (show Measurable fun p : ℝ × ℝ => |p.1 - p.2| by fun_prop)
  obtain ⟨Q, q1, q2, q3, q4⟩ := lift_coupling (μ n) ν ha hb (P.map fun w => (Y n w, Z w))
    (by rw [Measure.map_map measurable_fst mp]; exact lY n) (by rw [Measure.map_map measurable_snd mp]; exact lZ) hC
  refine ⟨Q, q1, q2, q3, ?_⟩
  change Q {z | (a z.1, b z.2) ∈ {p : ℝ × ℝ | ε ≤ |p.1 - p.2|}} ≤ _
  rw [q4, Measure.map_apply mp hC]
  exact hn

end CriticalFK.P484
