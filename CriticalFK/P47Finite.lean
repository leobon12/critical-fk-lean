import CriticalFK.P47Measurability
import CriticalFK.P47Vague
import MoT.S03A6B

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P47
open S01

def centralSlab (K : ℝ) : Set ℂ := {z | Real.exp (-K) ≤ ‖z‖ ∧ ‖z‖ ≤ Real.exp K}

theorem centralSlab_compact (K : ℝ) : IsCompact (centralSlab K) := by
  have he : centralSlab K = {z : ℂ | Real.exp (-K) ≤ ‖z‖} ∩ Metric.closedBall 0 (Real.exp K) := by
    ext z
    simp [centralSlab, Metric.mem_closedBall, dist_zero_right]
  rw [he]
  exact (isCompact_closedBall _ _).inter_left (isClosed_le continuous_const continuous_norm)

theorem centralSlab_subset (K : ℝ) : centralSlab K ⊆ points deletedPlane := by
  intro z hz
  rw [MoT.S03A6B.points_del]
  exact norm_ne_zero_iff.mp ((Real.exp_pos _).trans_le hz.1).ne'

theorem punctured_cover (K : ℝ) : points deletedPlane ⊆ centralSlab K ∪ cylinderTail K := by
  intro z hz
  have hz' : z ≠ 0 := by simpa only [MoT.S03A6B.points_del, mem_compl_iff, mem_singleton_iff] using hz
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz'
  by_cases ht : K < |Real.log ‖z‖|
  · exact Or.inr ⟨hz', ht⟩
  · have hl := abs_le.mp (le_of_not_gt ht)
    exact Or.inl ⟨(Real.le_log_iff_exp_le hn).mp hl.1, (Real.log_le_iff_le_exp hn).mp hl.2⟩

theorem total_le_central_add_tail (K : ℝ) {μ : Measure ℂ}
    (hμ : μ (points deletedPlane)ᶜ = 0) :
    μ univ ≤ μ (centralSlab K) + μ (cylinderTail K) := by
  have hu : μ univ = μ (points deletedPlane) := by
    have he := Measure.restrict_eq_self_of_ae_mem (μ := μ) (by rw [ae_iff]; exact hμ)
    simpa only [Measure.restrict_apply_univ] using congrArg (fun ν : Measure ℂ => ν univ) he.symm
  rw [hu]
  exact (measure_mono (punctured_cover K)).trans (measure_union_le _ _)

theorem finite_of_local_tail {μ : Measure ℂ} (hμ : LocalMeasure deletedPlane μ)
    {K : ℝ} (hK : μ (cylinderTail K) < ⊤) : μ univ < ⊤ :=
  (total_le_central_add_tail K hμ.1).trans_lt
    (ENNReal.add_lt_top.mpr ⟨hμ.2 _ (centralSlab_compact K) (centralSlab_subset K), hK⟩)

theorem ae_finite_of_moment {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ≥0∞} (hm : Measurable X) {s : ℝ} (hs : 0 < s) (hX : Moment P s X < ⊤) :
    ∀ᵐ ω ∂P, X ω < ⊤ := by
  filter_upwards [ae_lt_top (hm.pow_const s) hX.ne] with ω hω
  by_contra hx
  have he : X ω = ⊤ := top_le_iff.mp (le_of_not_gt hx)
  simpa [he, ENNReal.top_rpow_of_pos hs] using hω

theorem goodChaos_total_pos {μ : Measure ℂ} (hμ : GoodChaos deletedPlane μ) :
    0 < μ univ := by
  have hne : (points deletedPlane).Nonempty := ⟨1, by rw [MoT.S03A6B.points_del]; simp⟩
  exact (hμ.2.2 _ deletedPlane.isOpen subset_rfl hne).trans_le (measure_mono (subset_univ _))

theorem no_end_atoms {μ : Measure ℂ} (hμ : LocalMeasure deletedPlane μ) :
    μ.map pt {pt 0} = 0 ∧ μ.map pt {pole} = 0 := by
  have hm : Measurable pt := (show Continuous pt from OnePoint.continuous_coe).measurable
  constructor
  · rw [Measure.map_apply hm (measurableSet_singleton _)]
    have he : pt ⁻¹' ({pt 0} : Set ST2.Sphere) = {0} := by
      ext z
      simp [pt]
    rw [he]
    exact measure_mono_null (by
      intro z hz
      have hz0 : z = 0 := hz
      rw [hz0, MoT.S03A6B.points_del]
      simp) hμ.1
  · rw [Measure.map_apply hm (measurableSet_singleton _)]
    have he : pt ⁻¹' ({pole} : Set ST2.Sphere) = ∅ := by
      ext z
      simp [pt, pole]
    rw [he, measure_empty]

end CriticalFK.P47
