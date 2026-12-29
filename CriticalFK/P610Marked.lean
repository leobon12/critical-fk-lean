import CriticalFK.P610Area
import CriticalFK.P25Meas
import CriticalFK.P91Split

/-! P610: the measurable kernel which attaches an area mark. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.P610

/-- The area kernel is defined on every input, including fields with zero chaos. -/
def areaKernel : Kernel S44.Duo ℂ := ⟨fun x => S41.area 2 x.1,
  measurable_area.comp measurable_fst⟩

instance : IsSFiniteKernel areaKernel := by
  have cover : (⋃ n, P25.Kn n) = H := by
    apply Subset.antisymm
    · exact iUnion_subset fun n => P25.Kn_sub n
    · intro z hz
      obtain ⟨n, hn⟩ := P25.Kn_nhds hz
      exact mem_iUnion.2 ⟨n, mem_of_mem_nhds hn⟩
  refine P47.kernel_sfinite_of_exhaustion _ (measurable_area.comp measurable_fst)
    (disjointed P25.Kn) (MeasurableSet.disjointed fun n => (P25.Kn_compact n).measurableSet)
    (disjoint_disjointed _) ?_ ?_
  · intro x
    rw [iUnion_disjointed, cover]
    exact area_off x.1
  · intro x n
    change S41.area 2 x.1 (disjointed P25.Kn n) < ⊤
    rw [P291.area_two]
    exact (measure_mono (disjointed_le P25.Kn n)).trans_lt
      ((P47.criticalChaos_local x.1).2 _ (P25.Kn_compact n) (P25.Kn_sub n))

theorem measurable_area_mark : Measurable fun x : S44.Duo =>
    (S41.area 2 x.1).map (Prod.mk x) := P91.measurable_graph areaKernel

theorem marked_apply {B : Set S49.MDuo} (hB : MeasurableSet B) :
    S49.markedLaw B = ∫⁻ x, S41.area 2 x.1 (Prod.mk x ⁻¹' B) ∂S44.duoLaw :=
  P91.graph_apply areaKernel hB

/-- Null sets of unmarked surfaces remain null after attaching an area mark. -/
theorem marked_fst_ae {p : S44.Duo → Prop} (hp : ∀ᵐ x ∂S44.duoLaw, p x) :
    ∀ᵐ q ∂S49.markedLaw, p q.1 := by
  obtain ⟨N, hN, mN, zN⟩ := exists_measurable_superset_of_null (ae_iff.1 hp)
  have hzero : S49.markedLaw (Prod.fst ⁻¹' N) = 0 := by
    rw [marked_apply (measurable_fst mN)]
    apply (lintegral_congr_ae ?_).trans (lintegral_zero)
    filter_upwards [show ∀ᵐ x ∂S44.duoLaw, x ∉ N from ae_iff.2 (by simpa only [not_not, setOf_mem_eq] using zN)] with x hx
    have e : Prod.mk x ⁻¹' (Prod.fst ⁻¹' N : Set S49.MDuo) = ∅ := by
      ext z; simp [hx]
    rw [e, measure_empty]
  filter_upwards [show ∀ᵐ q ∂S49.markedLaw, q.1 ∉ N from ae_iff.2 (by simpa only [not_not, preimage] using hzero)] with q hq
  by_contra hn
  exact hq (hN hn)

theorem marked_fst_aemeasurable {Y : Type*} [MeasurableSpace Y]
    {f : S44.Duo → Y} (hf : AEMeasurable f S44.duoLaw) :
    AEMeasurable (fun q : S49.MDuo => f q.1) S49.markedLaw :=
  ⟨fun q => hf.mk f q.1, hf.measurable_mk.comp measurable_fst,
    marked_fst_ae hf.ae_eq_mk⟩

theorem marked_integral {f : S49.MDuo → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ q, f q ∂S49.markedLaw = ∫⁻ x, ∫⁻ z, f (x, z) ∂S41.area 2 x.1 ∂S44.duoLaw := by
  rw [S49.markedLaw, Measure.lintegral_bind measurable_area_mark.aemeasurable hf.aemeasurable]
  exact lintegral_congr fun x => lintegral_map hf measurable_prodMk_left

end CriticalFK.P610

#print axioms CriticalFK.P610.marked_fst_ae
#print axioms CriticalFK.P610.marked_integral
