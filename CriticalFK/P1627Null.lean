import CriticalFK.P52NullTransfer
import CriticalFK.P52DiskClass
import CriticalFK.P53PinnedLaws
import CriticalFK.P1433

/-! P1627: a fixed set carries almost surely no critical area of the zero boundary field of a disk if and only if it is a
Lebesgue null set. One direction is `P52.localAC_null`; for the other one the null property passes to the whole plane
field, where it is invariant under translations. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1627
open S01 MoT.S03S2

theorem l22 : S01.L2_2 := P1433.l22
theorem e22 : S01.E2_2 := P53.E2_2_of l22

theorem meas_null (U : Window) {N : Set ℂ} (hN : MeasurableSet N) : MeasurableSet {h : Fld U | criticalChaos h N = 0} :=
  ((Measure.measurable_coe hN).comp (P52.criticalChaos_measurable l22 U)) (measurableSet_singleton 0)

/-- Translation of a null set. -/
theorem plane_translate {N : Set ℂ} (hN : MeasurableSet N) (h0 : ∀ᵐ h ∂wholePlaneLaw, criticalChaos h N = 0) (a : ℂ) :
    ∀ᵐ h ∂wholePlaneLaw, criticalChaos h ((fun z => z + a) ⁻¹' N) = 0 := by
  have := P52.wholePlane_probability
  let A := (fun z : ℂ => z + a) ⁻¹' N
  have hA : MeasurableSet A := (measurable_id.add_const a) hN
  let ρ := unitTest (⊤ : Window)
  have hρ : (∫ z, ρ z) = 1 := Lib.N25_2Pin.mass_unitTest (by simp [points])
  have hm := meas_null (⊤ : Window) hA
  have hchg := (l22 ⊤ wholePlaneLaw inferInstance P52.wholePlane_localAC).2.2.2 ⊤ (fun z => z + a) (P52.conf_translate a)
  have hc := e22 ⊤ ⊤ wholePlaneLaw inferInstance P52.wholePlane_localAC (fun z => z + a) (P52.conf_translate a)
  have h1 : ∀ᵐ h ∂wholePlaneLaw.map (pin ρ), criticalChaos h A = 0 := by
    rw [← P52.translate_pinned_law a ρ hρ]
    refine (ae_map_iff ((P52.measurable_pin ρ).comp hchg.1).aemeasurable hm).2 ?_
    filter_upwards [h0, hc] with h hh he
    refine (P52.criticalChaos_shift_null _ _ A).mpr ?_
    rwa [← he, Measure.map_apply (show Measurable (fun z : ℂ => z + a) from measurable_id.add_const a) hN] at hh
  exact (ae_of_ae_map (P52.measurable_pin ρ).aemeasurable h1).mono fun h hh => (P52.criticalChaos_shift_null _ _ A).mp hh

theorem plane_volume {N : Set ℂ} (hN : MeasurableSet N) (h0 : ∀ᵐ h ∂wholePlaneLaw, criticalChaos h N = 0) :
    volume N = 0 := by
  have := P52.wholePlane_probability
  have hm : MeasurableSet {p : ℂ × PlaneField | criticalChaos p.2 ((fun z => z + p.1) ⁻¹' N) = 0} :=
    P52.measurableSet_null_sections (P52.criticalChaos_measurable l22 ⊤) P52.criticalChaos_local
      (A := fun a : ℂ => (fun z => z + a) ⁻¹' N) ((measurable_snd.add measurable_fst) hN)
  have h1 : ∀ᵐ h ∂wholePlaneLaw, ∀ᵐ a : ℂ, criticalChaos h ((fun z => z + a) ⁻¹' N) = 0 :=
    (Measure.ae_ae_comm hm).mp (ae_of_all _ fun a => plane_translate hN h0 a)
  have h2 := (l22 ⊤ wholePlaneLaw inferInstance P52.wholePlane_localAC).1.2.1
  obtain ⟨h, ha, hg⟩ := (h1.and h2).exists
  have hloc := P52.criticalChaos_local (U := ⊤) h
  have : IsFiniteMeasureOnCompacts (criticalChaos h) := ⟨fun K hK => hloc.2 K hK (subset_univ _)⟩
  have m2 : MeasurableSet {p : ℂ × ℂ | p.2 + p.1 ∉ N} := ((measurable_snd.add measurable_fst) hN).compl
  have h3 : ∀ᵐ a : ℂ, ∀ᵐ z ∂criticalChaos h, z + a ∉ N := ha.mono fun a h => measure_eq_zero_iff_ae_notMem.1 h
  have h4 := (Measure.ae_ae_comm (p := fun a z => z + a ∉ N) m2).mp h3
  have hne : criticalChaos h ≠ 0 := fun h0 => by
    have := hg.2.2 univ isOpen_univ (subset_univ _) univ_nonempty
    simp [h0] at this
  have : (ae (criticalChaos h)).NeBot := ae_neBot.2 hne
  obtain ⟨z, hz⟩ := h4.exists
  have h5 := measure_eq_zero_iff_ae_notMem.2 hz
  have e : (fun a : ℂ => z + a) ⁻¹' N = {a | z + a ∈ N} := rfl
  rwa [← measure_preimage_add volume z N]

/-- **A disk.** -/
theorem disk_volume (z : ℂ) {r : ℝ} (hr : 0 < r) {A : Set ℂ} (hA : MeasurableSet A) :
    (∀ᵐ h ∂diskLaw z r, criticalChaos h A = 0) ↔ volume (A ∩ Metric.ball z r) = 0 := by
  have hP := P52.disk_probability z hr
  have hAC := P52.disk_localAC z hr
  constructor
  · intro h
    have key : ∀ s : ℝ, s < r → volume (A ∩ Metric.ball z s) = 0 := by
      intro s hsr
      by_cases hs : 0 < s
      swap
      · rw [Metric.ball_eq_empty.2 (not_lt.1 hs), inter_empty, measure_empty]
      let V := diskWindow z s
      have hVU : V ≤ diskWindow z r := Metric.ball_subset_ball hsr.le
      have hne : (points V).Nonempty := ⟨z, Metric.mem_ball_self hs⟩
      have hρ : (∫ w, unitTest V w) = 1 := Lib.N25_2Pin.mass_unitTest hne
      have hm := meas_null V hA
      have hV := P53.pinned_gff_equivalent (P53.disk_greenian z hr) (P53.disk_inside hsr) hne (unitTest V) hρ
      have h1 : ∀ᵐ k ∂pinnedReference V (unitTest V), criticalChaos k A = 0 := by
        refine (P35.ae_congr_class hV).1 ?_
        rw [ae_map_iff (P40.measurable_pin_restrict hVU _).aemeasurable hm]
        filter_upwards [h, ((l22 _ _ hP hAC).2.1 V hVU).2] with k hk he
        refine (P52.criticalChaos_shift_null _ _ A).mpr ?_
        rw [he]
        exact Measure.restrict_le_self.absolutelyContinuous hk
      have hW := P52.wholePlane_probability
      have h2 := ae_of_ae_map (P40.measurable_pin_restrict le_top _).aemeasurable h1
      refine plane_volume (hA.inter measurableSet_ball) ?_
      filter_upwards [h2, ((l22 _ _ hW P52.wholePlane_localAC).2.1 V le_top).2] with k hk he
      have h3 := (P52.criticalChaos_shift_null _ _ A).mp hk
      rwa [he, Measure.restrict_apply hA] at h3
    have e : A ∩ Metric.ball z r = ⋃ n : ℕ, A ∩ Metric.ball z (r - 1 / ((n : ℝ) + 1)) := by
      rw [← inter_iUnion]
      congr 1
      ext w
      simp only [Metric.mem_ball, mem_iUnion]
      refine ⟨fun hw => ?_, fun ⟨n, hn⟩ => hn.trans (by linarith [Nat.one_div_pos_of_nat (α := ℝ) (n := n)])⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hw)
      exact ⟨n, by linarith⟩
    rw [e]
    exact measure_iUnion_null fun n => key _ (by linarith [Nat.one_div_pos_of_nat (α := ℝ) (n := n)])
  · intro h
    filter_upwards [P52.localAC_null l22 e22 _ _ hP hAC (hA.inter measurableSet_ball) h] with k hk
    refine measure_mono_null (t := (A ∩ Metric.ball z r) ∪ (points (diskWindow z r))ᶜ) (fun w hw => ?_)
      (measure_union_null hk (P52.criticalChaos_local k).1)
    by_cases h : w ∈ Metric.ball z r
    · exact Or.inl ⟨hw, h⟩
    · exact Or.inr h

end CriticalFK.P1627
#print axioms CriticalFK.P1627.disk_volume
