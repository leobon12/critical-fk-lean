import CriticalFK.P52Selector
import CriticalFK.P52Reference
import CriticalFK.P52TranslationNull

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P52
open S01

theorem wholePlane_null (H : L2_2) (E : E2_2) {N : Set ℂ}
    (hN : MeasurableSet N) (h0 : volume N = 0) :
    ∀ᵐ h ∂wholePlaneLaw, criticalChaos h N = 0 := by
  haveI := wholePlane_probability
  obtain ⟨a, ha⟩ := exists_translate_ae_null wholePlaneLaw
    (criticalChaos_measurable H ⊤) criticalChaos_local hN h0
  let A := (fun z : ℂ => z + a) ⁻¹' N
  have hA : MeasurableSet A := (measurable_id.add_const a) hN
  let ρ := unitTest (⊤ : Window)
  have hρ : (∫ z, ρ z) = 1 := Lib.N25_2Pin.mass_unitTest (by simp [points])
  have hm : MeasurableSet {h : PlaneField | criticalChaos h A = 0} :=
    ((Measure.measurable_coe hA).comp (criticalChaos_measurable H ⊤)) (measurableSet_singleton 0)
  have hp : ∀ᵐ h ∂wholePlaneLaw.map (pin ρ), criticalChaos h A = 0 := by
    rw [ae_map_iff (measurable_pin ρ).aemeasurable hm]
    filter_upwards [ha] with h hh
    exact (criticalChaos_shift_null h _ A).mpr hh
  rw [← translate_pinned_law a ρ hρ] at hp
  have hchg := (H ⊤ wholePlaneLaw inferInstance wholePlane_localAC).2.2.2
    ⊤ (fun z => z + a) (conf_translate a)
  have hp' := ae_of_ae_map ((measurable_pin ρ).comp hchg.1).aemeasurable hp
  have hc := E ⊤ ⊤ wholePlaneLaw inferInstance wholePlane_localAC
    (fun z => z + a) (conf_translate a)
  filter_upwards [hp', hc] with h hh he
  rw [← he, Measure.map_apply (show Measurable (fun z : ℂ => z + a) from
    measurable_id.add_const a) hN]
  exact (criticalChaos_shift_null _ _ A).mp hh

theorem pinnedReference_null (H : L2_2) (E : E2_2) (U : Window)
    (ρ : Test U) {N : Set ℂ} (hN : MeasurableSet N) (h0 : volume N = 0) :
    ∀ᵐ h ∂pinnedReference U ρ, criticalChaos h N = 0 := by
  haveI := wholePlane_probability
  have hr := (H ⊤ wholePlaneLaw inferInstance wholePlane_localAC).2.1 U le_top
  have hm : MeasurableSet {h : Fld U | criticalChaos h N = 0} :=
    ((Measure.measurable_coe hN).comp (criticalChaos_measurable H U)) (measurableSet_singleton 0)
  change ∀ᵐ h ∂wholePlaneLaw.map ((pin ρ) ∘ restrictField U), criticalChaos h N = 0
  rw [ae_map_iff ((measurable_pin ρ).comp hr.1).aemeasurable hm]
  filter_upwards [wholePlane_null H E hN h0, hr.2] with h hn he
  apply (criticalChaos_shift_null _ _ N).mpr
  rw [he, Measure.restrict_apply hN]
  exact measure_mono_null inter_subset_left hn

theorem localAC_null (H : L2_2) (E : E2_2) (U : Window)
    (P : Measure (Fld U)) (hP : IsProbabilityMeasure P) (hAC : LocalAC U P)
    {N : Set ℂ} (hN : MeasurableSet N) (h0 : volume N = 0) :
    ∀ᵐ h ∂P, criticalChaos h N = 0 := by
  obtain ⟨V, ρ, hcover, hV⟩ := hAC
  have hsub (n : ℕ) : V n ≤ U := by
    intro z hz
    change z ∈ points U
    rw [hcover]
    exact mem_iUnion.mpr ⟨n, hz⟩
  have hall : ∀ n, ∀ᵐ h ∂P, criticalChaos h (N ∩ points (V n)) = 0 := by
    intro n
    by_cases hn : (points (V n)).Nonempty
    · have href := Measure.AbsolutelyContinuous.ae_le (hV n hn).1.2.2
      have href' := href (pinnedReference_null H E (V n) (ρ n) hN h0)
      have hp := ae_of_ae_map (hV n hn).2.aemeasurable href'
      have hr := (H U P hP ⟨V, ρ, hcover, hV⟩).2.1 (V n) (hsub n)
      filter_upwards [hp, hr.2] with h hh he
      have hh' := (criticalChaos_shift_null _ _ N).mp hh
      rwa [he, Measure.restrict_apply hN] at hh'
    · simp only [not_nonempty_iff_eq_empty.mp hn, inter_empty, measure_empty,
        eventually_const]
  filter_upwards [ae_all_iff.mpr hall] with h hh
  apply measure_mono_null (t := (points U)ᶜ ∪ ⋃ n, N ∩ points (V n))
    (fun z hz => ?_) (measure_union_null (criticalChaos_local h).1 (measure_iUnion_null hh))
  by_cases hzU : z ∈ points U
  · rw [hcover] at hzU
    obtain ⟨n, hn⟩ := mem_iUnion.mp hzU
    exact Or.inr (mem_iUnion.mpr ⟨n, hz, hn⟩)
  · exact Or.inl hzU

#print axioms localAC_null
end CriticalFK.P52
