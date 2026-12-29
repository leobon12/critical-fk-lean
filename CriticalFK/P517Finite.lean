import CriticalFK.I01StatementsConformalBridge
import CriticalFK.P418Repaired
import CriticalFK.P46ChartReads
import CriticalFK.P193Laws

/-! Exact finite coordinates and marginal readers on the given coupling. -/
noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal Classical
namespace CriticalFK.P517

variable {Ω : Type} [MeasurableSpace Ω]

theorem coordinate_spec (x : I01.SpatialData Ω) (ω : Ω) (j : ℕ)
    (z : ST2.Sphere) :
    x.coordinate ω j z = ST4.uniformization
      (ST1.representative (x.finite j ω).1.1).1 (x.finite j ω).1.2
        ((x.placement ω j).symm z) := by
  obtain ⟨g, hg⟩ := (ST4.uniformization_spec_of P266.uniformizationExists
    (ST1.representative (x.finite j ω).1.1).1 (x.finite j ω).1.2).1.1
  have h : ∃ f : ST2.Sphere ≃ₜ ST2.Sphere, ∀ z,
      f z = ST4.uniformization (ST1.representative (x.finite j ω).1.1).1
        (x.finite j ω).1.2 ((x.placement ω j).symm z) :=
    ⟨(x.placement ω j).symm.trans g, fun z => congrFun hg _⟩
  unfold I01.SpatialData.coordinate
  rw [dite_eq_left h]
  exact h.choose_spec z

theorem coordinate_marks (x : I01.SpatialData Ω) (ω : Ω) (j : ℕ) (i : Fin 3) :
    x.coordinate ω j (x.finiteMarks ω j i) = ST2.standardMarks i := by
  rw [coordinate_spec]
  change ST4.uniformization _ _ ((x.placement ω j).symm
    (x.placement ω j ((x.finite j ω).1.2.val i))) = _
  rw [Homeomorph.symm_apply_apply]
  exact ((ST4.uniformization_spec_of P266.uniformizationExists _ _).2 i).trans (P266.target_standard i).symm

theorem measurable_state (x : I01.SpatialData Ω) (hx : Measurable x.limit) :
    Measurable x.state :=
  P46.measurable_resampledState.comp ((hx.fst.fst).prodMk hx.snd)

theorem seeds_probability : IsProbabilityMeasure I01.seedsLaw := by
  haveI : IsProbabilityMeasure I01.seedLaw := ⟨by norm_num [I01.seedLaw]⟩
  unfold I01.seedsLaw
  infer_instance

theorem finite_sample_law (x : I01.SpatialData Ω) (hx : I01.IsSpatialExtraction x)
    (j : ℕ) : x.law.map (fun ω => (x.finite j ω).1) =
      ST1.sampleMeasure (ST4.size (x.index j)) := by
  have := seeds_probability
  change x.law.map (Prod.fst ∘ x.finite j) = _
  rw [← Measure.map_map measurable_fst (hx.2.2.1 j).1,
    (hx.2.2.1 j).2]
  exact Measure.fst_prod

theorem hasMarginals (x : I01.SpatialData Ω) (hx : I01.IsSpatialExtraction x)
    (ξ : Ioi (0 : ℝ)) (D : ST2.DGMetric) (hD : ST2.IsCriticalDG ξ D) (c : ℝ) :
    (I01.jointExtraction x D c).HasMarginals x.law := by
  have hm := measurable_state x hx.2.2.2.1
  exact ⟨hx.1, fun j => ⟨(hx.2.2.1 j).1.fst, finite_sample_law x hx j⟩,
    P418.state_fst.comp hm,
    (P418.metric_realization ξ D hD).measurable_metric.comp (P418.state_fst.comp hm)⟩

theorem criticalSphereLaw : ST2.CriticalSphereLaw ST2.Pcrit := by
  rw [P266.pcrit_eq]
  exact P266.theorem_1_1.1.1.1

theorem sampling_marks_distinct :
    ∀ᵐ y ∂S09.sphereSamplingLaw, Function.Injective y.2 := by
  obtain ⟨A, hA⟩ := criticalSphereLaw.area
  have hno : ∀ᵐ s ∂(ST2.Pcrit : Measure ST2.State),
      ∀ z, (s.2 : Measure ST2.Sphere) {z} = 0 := by
    filter_upwards [hA.no_atoms, hA.equals_nu] with s hn he
    rwa [he] at hn
  apply P49.ae_bind_of_measurable P189.sampling_measurable.aemeasurable
    (measurable_snd P49.measurableSet_distinct)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hno] with s hs
  exact (ae_map_iff measurable_prodMk_left.aemeasurable
    (measurable_snd P49.measurableSet_distinct)).2 (P49.threeAreaMarks_distinct _ hs)

theorem marks_distinct (x : I01.SpatialData Ω) (hx : I01.IsSpatialExtraction x) :
    ∀ᵐ ω ∂x.law, Function.Injective (x.marks ω) := by
  have h := sampling_marks_distinct
  rw [← hx.2.2.2.2.1] at h
  exact ae_of_ae_map hx.2.2.2.1.aemeasurable h

theorem exact_marks (x : I01.SpatialData Ω) (T : ℕ → ℝ)
    (hx : I01.IsEarlySpatialExtraction x T) :
    ∀ᵐ ω ∂x.law, Function.Injective (x.marks ω) ∧
      (∀ i, Tendsto (fun j => x.finiteMarks ω j i) atTop (𝓝 (x.marks ω i))) ∧
      ∀ j i, x.coordinate ω j (x.finiteMarks ω j i) = ST2.standardMarks i := by
  filter_upwards [marks_distinct x hx.1, hx.1.2.2.2.2.2] with ω hω hsp
  exact ⟨hω, hsp.2.2.2.2, coordinate_marks x ω⟩

end CriticalFK.P517
