import CriticalFK.P466Cov
import CriticalFK.P466Walk
import IGBlueprint.Lib.N29_8FinGraph
import IGBlueprint.Lib.N5_2

/-!
# Two injective paths with one trace
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology IGBlueprint
open scoped NNReal Classical
namespace CriticalFK.P466
open S44

/-- Two injective paths from one point to infinity with the same trace differ by a change of time. -/
theorem same_range {T T' : ℝ≥0 → ℂ} (hT : Continuous T) (hi : Function.Injective T) (hT' : Continuous T') (hi' : Function.Injective T')
    (h0 : T 0 = T' 0) (hf : Tendsto T' atTop (Bornology.cobounded ℂ)) (hr : range T = range T') :
    ∃ φ : ℝ≥0 → ℝ≥0, StrictMono φ ∧ Continuous φ ∧ Function.Surjective φ ∧ φ 0 = 0 ∧ ∀ u, T' (φ u) = T u := by
  have hp : IsProperMap T' := by
    rw [isProperMap_iff_tendsto_cocompact]
    refine ⟨hT', ?_⟩
    have : cocompact ℝ≥0 ≤ atTop := by
      rw [cocompact_eq_atTop]
    rw [← Metric.cobounded_eq_cocompact (α := ℂ)]
    exact hf.mono_left this
  have he : IsClosedEmbedding T' := .of_continuous_injective_isClosedMap hT' hi' hp.isClosedMap
  have h1 : ∀ u, ∃ v, T' v = T u := fun u => by
    have : T u ∈ range T' := hr ▸ mem_range_self u
    exact this
  choose φ hφ using h1
  have hc : Continuous φ := by
    rw [he.isEmbedding.continuous_iff]
    have : T' ∘ φ = T := funext hφ
    rw [this]; exact hT
  have hinj : Function.Injective φ := fun u v e => hi (by rw [← hφ u, ← hφ v, e])
  have h2 : φ 0 = 0 := hi' (by rw [hφ, h0])
  refine ⟨φ, ?_, hc, fun v => ?_, h2, hφ⟩
  · rcases hc.strictMono_of_inj hinj with h | h
    · exact h
    · have := h (zero_lt_one : (0 : ℝ≥0) < 1)
      rw [h2] at this; exact absurd this not_lt_zero
  · have : T' v ∈ range T := hr ▸ mem_range_self v
    obtain ⟨u, hu⟩ := this
    exact ⟨u, hi' (by rw [hφ, hu])⟩

/-- The curve of a path to infinity. -/
def rayC (η : ℝ≥0 → ℂ) : Curve := Curve.ofFun fun u => if u < 1 then pt (η (u / (1 - u)).toNNReal) else pole

theorem comap_pole : comap pt (𝓝 pole) = Bornology.cobounded ℂ := by
  rw [Metric.cobounded_eq_cocompact, ← coclosedCompact_eq_cocompact]
  exact OnePoint.comap_coe_nhds_infty

theorem ray_cont {η : ℝ≥0 → ℂ} (hc : Continuous η) (hf : Tendsto η atTop (Bornology.cobounded ℂ)) :
    ContinuousOn (fun u : ℝ => if u < 1 then pt (η (u / (1 - u)).toNNReal) else pole) (Icc 0 1) := by
  have hf' : Tendsto (pt ∘ η) atTop (𝓝 pole) := tendsto_comap_iff.1 (comap_pole ▸ hf)
  set F : ℝ → Sph := fun u => if u < 1 then pt (η (u / (1 - u)).toNNReal) else pole with hF
  have he : ∀ u : ℝ, u < 1 → F u = pt (η (u / (1 - u)).toNNReal) := fun u hu => ite_eq_left hu
  have h1 : F 1 = pole := ite_eq_right (lt_irrefl _)
  show ContinuousOn F (Icc 0 1)
  intro u hu
  rcases hu.2.lt_or_eq with h | h
  · have h2 : ContinuousAt (fun u : ℝ => pt (η (u / (1 - u)).toNNReal)) u :=
      OnePoint.continuous_coe.continuousAt.comp (hc.continuousAt.comp (Lib.N29_8Fin.time_cont h))
    refine (h2.congr ?_).continuousWithinAt
    filter_upwards [Iio_mem_nhds h] with v hv using (he v hv).symm
  · rw [h]
    have h2 : ContinuousWithinAt F (Iio 1) 1 := by
      unfold ContinuousWithinAt; rw [h1]
      refine (hf'.comp Lib.N29_8Fin.time_tendsto).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with v hv using (he v hv).symm
    refine (continuousWithinAt_insert_self.2 h2).mono fun v hv => ?_
    rcases hv.2.lt_or_eq with h | h
    · exact mem_insert_of_mem _ h
    · exact h ▸ mem_insert _ _

theorem ray_trace {η : ℝ≥0 → ℂ} (hc : Continuous η) (hf : Tendsto η atTop (Bornology.cobounded ℂ)) :
    pt ⁻¹' (rayC η).trace = range η := by
  set F : ℝ → Sph := fun u => if u < 1 then pt (η (u / (1 - u)).toNNReal) else pole with hF
  have he : ∀ u : ℝ, u < 1 → F u = pt (η (u / (1 - u)).toNNReal) := fun u hu => ite_eq_left hu
  have h1 : F 1 = pole := ite_eq_right (lt_irrefl _)
  have hF' : ContinuousOn F (Icc 0 1) := ray_cont hc hf
  have ht : (rayC η).trace = F '' Icc 0 1 := Lib.N5_2.trace_ofFun hF'
  rw [ht]
  ext z; constructor
  · rintro ⟨u, hu, e⟩
    rcases hu.2.lt_or_eq with h | h
    · rw [he u h] at e; exact ⟨_, OnePoint.coe_injective e⟩
    · rw [h, h1] at e; exact absurd e.symm (OnePoint.coe_ne_infty z)
  · rintro ⟨r, rfl⟩
    have h2 := qt_mem r
    exact ⟨qt r, ⟨h2.1, h2.2.le⟩, by rw [he _ h2.2]; show pt (η (pt' (qt r))) = _; rw [pt'_qt]⟩

theorem trunk_trace {k : HField} (hs : (line k).Simple) (hc : halfChord (line k)) : pt ⁻¹' (line k).trace = range (trunkAt k) := by
  ext z; constructor
  · rintro ⟨u, hu, e⟩
    rcases hu.2.lt_or_eq with h | h
    · refine ⟨pt' u, OnePoint.coe_injective (?_ : pt _ = pt z)⟩
      rw [← run_trunk hs hc, qt_pt' ⟨hu.1, h⟩]; exact e
    · rw [h, show (line k).run 1 = pole from hc.2.1] at e; exact absurd e.symm (OnePoint.coe_ne_infty z)
  · rintro ⟨r, rfl⟩
    have h2 := qt_mem r
    exact ⟨qt r, ⟨h2.1, h2.2.le⟩, run_trunk hs hc r⟩

/-- **The change of time between a path and the trunk with the same curve.** -/
theorem time_of_curve {η : ℝ≥0 → ℂ} (hc : Continuous η) (hi : Function.Injective η) (h0 : η 0 = 0) {k : HField}
    (hf : Tendsto η atTop (Bornology.cobounded ℂ)) (hs : (line k).Simple) (hh : halfChord (line k)) (kc : Continuous (trunkAt k))
    (ki : Function.Injective (trunkAt k)) (k0 : trunkAt k 0 = 0) (kf : Tendsto (fun u => pt (trunkAt k u)) atTop (𝓝 pole))
    (e : rayC η = line k) :
    ∃ φ : ℝ≥0 → ℝ≥0, StrictMono φ ∧ Continuous φ ∧ Function.Surjective φ ∧ φ 0 = 0 ∧ ∀ u, trunkAt k (φ u) = η u := by
  refine same_range hc hi kc ki (by rw [h0, k0]) ?_ ?_
  · have : Tendsto (trunkAt k) atTop (comap pt (𝓝 pole)) := tendsto_comap_iff.2 kf
    rwa [comap_pole] at this
  · rw [← ray_trace hc hf, e, trunk_trace hs hh]

end CriticalFK.P466
