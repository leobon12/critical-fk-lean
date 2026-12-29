import CriticalFK.F13Metric

open Set Filter Topology TopologicalSpace MeasureTheory Metric
open scoped ENNReal

namespace CriticalFK.F13

universe u

/-- A finite net admits a Borel projection moving points by its covering radius. -/
theorem measurable_finite_projection {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (s : Set X) (hs : s.Finite) (hne : s.Nonempty)
    {r : ℝ} (hcover : ∀ x : X, ∃ y ∈ s, dist x y < r) :
    ∃ p : X → s, Measurable p ∧ ∀ x : X, dist x (p x : X) < r := by
  classical
  letI : Finite s := hs.to_subtype
  letI : Nonempty s := hne.to_subtype
  obtain ⟨f, hf⟩ := exists_surjective_nat s
  have h (x : X) : ∃ n : ℕ, dist x (f n : X) < r := by
    obtain ⟨y, hy, hd⟩ := hcover x
    obtain ⟨n, hn⟩ := hf ⟨y, hy⟩
    exact ⟨n, by simpa [hn] using hd⟩
  refine ⟨fun x => f (Nat.find (h x)), ?_, fun x => Nat.find_spec (h x)⟩
  exact (measurable_of_countable f).comp (measurable_find h
    (fun n => (isOpen_lt (continuous_id.dist continuous_const) continuous_const).measurableSet))

/-- Every compact finite-measure space is approximated by its finite nets,
with the original mass pushed through a measurable projection. -/
theorem finite_approximation (X : CompactMM.{u}) {ε : ℝ} (hε : 0 < ε) :
    ∃ Y : CompactMM.{u}, Finite Y ∧ ghpDist X.measure Y.measure ≤ ε := by
  classical
  obtain ⟨s, _, hs, hc⟩ := finite_cover_balls_of_compact (isCompact_univ : IsCompact (univ : Set X)) hε
  have hcover (x : X) : ∃ y ∈ s, dist x y < ε := by
    simpa only [mem_iUnion, mem_ball, exists_prop] using hc (mem_univ x)
  have hne : s.Nonempty := by
    obtain ⟨x⟩ := (inferInstance : Nonempty X)
    obtain ⟨y, hy, _⟩ := hcover x
    exact ⟨y, hy⟩
  letI : Finite s := hs.to_subtype
  letI : Nonempty s := hne.to_subtype
  obtain ⟨p, hp, hd⟩ := measurable_finite_projection (X := X) s hs hne hcover
  have hpB : @Measurable X s _ (borel s) p := by
    rwa [← BorelSpace.measurable_eq (α := ↥s)]
  borelize ↥s
  let Y : CompactMM.{u} := ⟨s, inferInstance, inferInstance, inferInstance, X.measure.map p, inferInstance⟩
  refine ⟨Y, inferInstanceAs (Finite s), ?_⟩
  have hv : Isometry (Subtype.val : s → X) := isometry_subtype_coe
  have hb := ghpEDist_le_common X.measure (X.measure.map p)
    (isometry_id : Isometry (id : X → X)) hv
  have hh : hausdorffEDist (range (id : X → X)) (range (Subtype.val : s → X)) ≤
      ENNReal.ofReal ε := by
    apply hausdorffEDist_le_of_mem_edist
    · rintro _ ⟨x, rfl⟩
      exact ⟨p x, mem_range_self (p x), by rw [edist_dist]; exact ENNReal.ofReal_le_ofReal (hd x).le⟩
    · rintro _ ⟨y, rfl⟩
      exact ⟨y, mem_range_self (y : X), by simp⟩
  have hm := prokhorov_map_dist_le X.measure measurable_id
    (hv.continuous.measurable.comp hpB) (fun x => (hd x).le)
  rw [Measure.map_map hv.continuous.measurable hpB] at hb
  have hb' : ghpEDist X.measure Y.measure ≤ ENNReal.ofReal ε := hb.trans (max_le hh hm)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hb').trans_eq (ENNReal.toReal_ofReal hε.le)

end CriticalFK.F13
