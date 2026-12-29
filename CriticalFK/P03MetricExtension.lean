import CriticalFK.P03FiniteEnds
import CriticalFK.P03Extension
import CriticalFK.P03Measurable

noncomputable section
open Set Filter Topology UniformSpace MeasureTheory
open LQGMetric.MetricGeometry
namespace CriticalFK.P03

/-- The metric on the original underlying sphere, with its original topology,
and the canonical isometry from the completion. -/
theorem finite_metric_extension {Y S : Type*} [MetricSpace Y] [MetricSpace S]
    [CompactSpace S] (j : Y → S) (hj : Topology.IsEmbedding j)
    (hd : DenseRange j) (hF : (range j)ᶜ.Finite)
    (hsmall : ShrinkingDiameters j) (hY : IsLengthSpace Y) :
    ∃ m : MetricSpace S, m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace = (inferInstance : TopologicalSpace S) ∧
      (letI : MetricSpace S := m
       IsLengthSpace S ∧ CompactSpace S ∧
         ∃ e : Completion Y ≃ᵢ S, ∀ y : Y, e (y : Completion Y) = j y) := by
  obtain ⟨⟨e, he⟩, -, hlen⟩ := finite_compactification j hj hd hF hsmall hY
  let m : MetricSpace S := e.symm.isEmbedding.comapMetricSpace e.symm
  refine ⟨m, rfl, ?_⟩
  letI : MetricSpace S := m
  have hi : Isometry e := by
    apply Isometry.of_dist_eq
    intro x y
    change dist (e.symm (e x)) (e.symm (e y)) = dist x y
    rw [e.symm_apply_apply, e.symm_apply_apply]
  let ei : Completion Y ≃ᵢ S := ⟨e.toEquiv, hi⟩
  exact ⟨length_of_dense_isometry ei ei.isometry ei.surjective.denseRange hlen,
    inferInstance, ei, he⟩

/-- Measurability from local distance entries. The output space has its
compact-open (equivalently, here, uniform) Borel sigma algebra. -/
theorem measurable_extension_of_entries
    {S : Type*} [MetricSpace S] [CompactSpace S] [SecondCountableTopology S]
    (a : ℕ → S) (ha : DenseRange a)
    {T : Type*} [MeasurableSpace T] (c : T → ℕ × ℕ → ℝ) (hc : Measurable c) :
    ∃ R : T → C(S × S, ℝ), Measurable R ∧
      (∀ t (d : C(S × S, ℝ)), distanceEntries a d = c t → R t = d) ∧
      (∀ t, c t ∉ range (distanceEntries a) → R t = 0) := by
  obtain ⟨-, R, hR, hleft, hzero⟩ := measurable_reconstruction a ha
  refine ⟨R ∘ c, hR.comp hc, ?_, ?_⟩
  · intro t d hd
    change R (c t) = d
    rw [← hd, hleft]
  · exact fun t ht => hzero (c t) ht

/-- Covariance on a dense common regular region extends to the completed
metrics. No simultaneous intersection over coordinate maps is involved. -/
theorem completed_covariance {S T A : Type*} [TopologicalSpace S] [TopologicalSpace T]
    (a : A → S) (ha : DenseRange a) (f : C(S, T))
    (d : C(S × S, ℝ)) (e : C(T × T, ℝ))
    (he : ∀ x y, e (f (a x), f (a y)) = d (a x, a y)) :
    ∀ x y, e (f x, f y) = d (x, y) := by
  have hc : Continuous (fun p : S × S => e (f p.1, f p.2)) := by fun_prop
  have h := (ha.prodMap ha).equalizer hc d.continuous
    (funext fun p => he p.1 p.2)
  exact fun x y => congrFun h (x, y)

end CriticalFK.P03
