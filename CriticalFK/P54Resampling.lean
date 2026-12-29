import CriticalFK.P49ThreeMarks
import CriticalFK.P54Consequences

/-! Consequences of the actual three-point resampling kernel. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical

namespace CriticalFK.P54

theorem no_atoms_of_three_distinct (μ : Measure ST2.Sphere) [IsProbabilityMeasure μ]
    (h : ∀ᵐ p ∂ST2.threeAreaMarks μ, ST2.DistinctMarks p) :
    ∀ x, μ {x} = 0 := by
  have hp := ae_of_ae_map P11.measurable_triple.aemeasurable h
  rw [ae_iff] at hp
  intro x
  have he : (μ.prod (μ.prod μ)) {(x, x, x)} = 0 := by
    apply measure_mono_null _ hp
    rintro y rfl
    intro hi
    exact (by decide : (0 : Fin 3) ≠ 1) (hi (by simp))
  rw [← singleton_prod_singleton, Measure.prod_prod,
    ← singleton_prod_singleton, Measure.prod_prod] at he
  simpa only [mul_eq_zero, or_self] using he

theorem no_atoms_of_resampling {P : ST2.Law} (h : ST2.ResamplingInvariant P) :
    ∀ᵐ s ∂(P : Measure ST2.State), ∀ x, (s.2 : Measure ST2.Sphere) {x} = 0 := by
  have hp := Measure.ae_ae_of_ae_bind h.kernel_measurable.aemeasurable h.distinct
  filter_upwards [hp] with s hs
  exact no_atoms_of_three_distinct (s.2 : Measure ST2.Sphere)
    (ae_of_ae_map measurable_prodMk_left.aemeasurable hs)

theorem critical_no_atoms_of (h : S01.U2_4_Resampling) :
    ∀ᵐ s ∂(ST2.Pcrit : Measure ST2.State),
      ∀ x, (s.2 : Measure ST2.Sphere) {x} = 0 :=
  no_atoms_of_resampling h

/-- Forgetting the fresh marks recovers the original state law. -/
theorem stateAndMarks_fst (P : ST2.Law) :
    (ST2.stateAndMarks P).map Prod.fst = (P : Measure ST2.State) := by
  ext E hE
  rw [Measure.map_apply measurable_fst hE, ST2.stateAndMarks,
    Measure.bind_apply (measurable_fst hE) P49.threeMarkKernel_measurable.aemeasurable]
  have he (s : ST2.State) :
      ((ST2.threeAreaMarks (s.2 : Measure ST2.Sphere)).map (fun p => (s, p)))
        (Prod.fst ⁻¹' E) = E.indicator (fun _ => (1 : ℝ≥0∞)) s := by
    have := P49.threeAreaMarks_probability (s.2 : Measure ST2.Sphere)
    rw [Measure.map_apply measurable_prodMk_left (measurable_fst hE)]
    by_cases hs : s ∈ E <;> simp [hs, Set.preimage, Set.indicator]
  simp_rw [he]
  rw [lintegral_indicator hE]
  simp

theorem stateAndMarks_ae_state {P : ST2.Law} {R : ST2.State → Prop}
    (h : ∀ᵐ s ∂(P : Measure ST2.State), R s) :
    ∀ᵐ sp ∂ST2.stateAndMarks P, R sp.1 := by
  rw [← stateAndMarks_fst P] at h
  exact ae_of_ae_map measurable_fst.aemeasurable h

/-- Once the area is a field functional, stationarity gives its sampled
coordinate rule for the actual kernel. -/
theorem resampled_area_of_equals {P : ST2.Law}
    (h : ST2.ResamplingInvariant P) {A : ST2.HMinusOne → Measure ST2.Sphere}
    (he : ∀ᵐ s ∂(P : Measure ST2.State), A s.1 = (s.2 : Measure ST2.Sphere)) :
    ∀ᵐ sp ∂ST2.stateAndMarks P,
      A (ST2.resampledState sp.1 sp.2).1 =
        (A sp.1.1).map (ST2.normalizingMap sp.2).symm := by
  have he' := he
  rw [← h.stationary] at he'
  have hr := ae_of_ae_map h.measurable_resampling he'
  filter_upwards [hr, stateAndMarks_ae_state he, h.area_rule] with sp hs ht ha
  exact hs.trans (ha.trans (congrArg (fun μ : Measure ST2.Sphere =>
    μ.map (ST2.normalizingMap sp.2).symm) ht.symm))

end CriticalFK.P54
