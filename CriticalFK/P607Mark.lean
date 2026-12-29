import CriticalFK.P607Unique
import CriticalFK.P47Vague
import CriticalFK.P603Mob
import CriticalFK.P281Disk
import CriticalFK.P291Bulk

/-! P607: the area marking kernel, its support, and the measurable marked chart. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P607
open S44 S49

def halfCompact (n : ℕ) : Set ℂ :=
  Metric.closedBall 0 ((n : ℝ) + 1) ∩ {z | ((n : ℝ) + 1)⁻¹ ≤ z.im}

theorem halfCompact_compact (n : ℕ) : IsCompact (halfCompact n) :=
  (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const Complex.continuous_im)

theorem halfCompact_subset (n : ℕ) : halfCompact n ⊆ H := by
  intro z hz
  exact lt_of_lt_of_le (by positivity : 0 < ((n : ℝ) + 1)⁻¹) hz.2

theorem halfCompact_union : (⋃ n, halfCompact n) = H := by
  apply Subset.antisymm (iUnion_subset halfCompact_subset)
  intro z hz
  have hz' : 0 < z.im := hz
  obtain ⟨n, hn⟩ := exists_nat_gt (max ‖z‖ z.im⁻¹)
  refine mem_iUnion.2 ⟨n, ?_, ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right]
    exact ((le_max_left _ _).trans hn.le).trans (by linarith)
  · apply (inv_le_comm₀ (by positivity) hz').2
    exact ((le_max_right _ _).trans hn.le).trans (by linarith)

theorem measurable_area : Measurable (S41.area 2 : HField → Measure ℂ) := by
  rw [show (S41.area 2 : HField → Measure ℂ) = S01.criticalChaos from funext P291.area_two]
  exact P47.measurable_criticalChaos hWin

def areaKernel : Kernel Duo ℂ :=
  ⟨fun x => S41.area 2 x.1, measurable_area.comp measurable_fst⟩

instance areaKernel_sfinite : IsSFiniteKernel areaKernel := by
  apply P47.kernel_sfinite_of_exhaustion _ _ (disjointed halfCompact)
    (MeasurableSet.disjointed fun n => (halfCompact_compact n).measurableSet)
    (disjoint_disjointed halfCompact)
  · intro x
    rw [iUnion_disjointed, halfCompact_union]
    rw [P291.area_two]
    exact (P47.criticalChaos_local x.1).1
  · intro x n
    rw [P291.area_two]
    exact (measure_mono (disjointed_subset _ _)).trans_lt
      ((P47.criticalChaos_local x.1).2 _ (halfCompact_compact n) (halfCompact_subset n))

theorem measurable_markKernel :
    Measurable (fun x : Duo => (S41.area 2 x.1).map (Prod.mk x)) :=
  P91.measurable_graph areaKernel

/-- Marking by area preserves every almost-sure property of the original sample,
including properties whose defining set is only null measurable. -/
theorem ae_mark {R : Duo → Prop} (h : ∀ᵐ x ∂duoLaw, R x) :
    ∀ᵐ p ∂markedLaw, R p.1 := by
  obtain ⟨N, hN, mN, h0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  have m : MeasurableSet (Prod.fst ⁻¹' N : Set MDuo) := measurable_fst mN
  refine measure_mono_null (t := Prod.fst ⁻¹' N) (fun p hp => hN hp) ?_
  rw [markedLaw, Measure.bind_apply m measurable_markKernel.aemeasurable]
  refine (lintegral_congr_ae ?_).trans lintegral_zero
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with x hx
  rw [Measure.map_apply measurable_prodMk_left m]
  have he : Prod.mk x ⁻¹' (Prod.fst ⁻¹' N) = (∅ : Set ℂ) := by
    ext z
    simp [hx]
  rw [he, measure_empty]

theorem mark_in_half : ∀ᵐ p ∂markedLaw, p.2 ∈ H := by
  apply P91.ae_graph areaKernel (measurable_snd QuantumZipper.isOpen_H.measurableSet)
  apply ae_of_all _
  intro x
  change ∀ᵐ z ∂S41.area 2 x.1, z ∈ H
  rw [P291.area_two]
  exact ae_iff.2 (P47.criticalChaos_local x.1).1

theorem marked_chart_aemeasurable :
    AEMeasurable (fun p : MDuo =>
      (chg 2 pWin (rootH p.2) p.1.1, (S41.sideLens 2 p.1.1).2)) markedLaw := by
  refine AEMeasurable.prodMk ?_ ((P281.measurable_sideLens 2).snd.comp measurable_fst.fst).aemeasurable
  apply S05M6.aemeasurable_chg 2 measurable_fst.fst.aemeasurable
  · exact mark_in_half.mono fun _ hp => P603.conf_rootH hp
  · intro z _
    exact (show Measurable fun p : MDuo => rootH p.2 z by unfold rootH; fun_prop).aemeasurable

/-- Only existence remains in the almost-sure reach statement. -/
theorem E2_reach_iff_cover (h : S44.Q14_beads) :
    S49.E2_reach ↔ ∀ᵐ p ∂markedLaw, ∃ j : Side × List ℕ, p ∈ At j.1 j.2 := by
  constructor
  · exact fun hr => hr.mono fun _ hp => hp.2.exists
  · intro hc
    filter_upwards [ae_mark h.1, hc] with p hp hpc
    exact reach_of_cover hp hpc

end CriticalFK.P607

#print axioms CriticalFK.P607.marked_chart_aemeasurable
#print axioms CriticalFK.P607.E2_reach_iff_cover
