import CriticalFK.P61BoundaryGeometry
import CriticalFK.P61BoundarySeed
import Mathlib.Analysis.SpecificLimits.Basic

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P61.Boundary
open S32

theorem open_failure_bound (hloc : F2_LocalComparison) (hscale : F2_Scaling)
    (z : ℝ) (r : ℝ) (hr : 0 < r) {V : Set ℝ} (hV : IsOpen V)
    (hVD : V ⊆ Metric.ball z r) (hVn : V.Nonempty) (m : ℕ) :
    S01.diskLaw z r {h | diskChaos z r h V = 0} ≤
      (S01.diskLaw (0:ℝ) 1 {h | diskChaos 0 1 h (Metric.ball 0 (1 / 2)) = 0}) ^ m := by
  simp only [F2_LocalComparison, edgeInterval_eq_ball] at hloc
  obtain ⟨c, s, hs, hdis⟩ := disjoint_disks_in_open hV hVn m
  obtain ⟨g, hg, hind, hcomp⟩ := hloc z r hr m c s
    (fun i => ⟨(hs i).1, (hs i).2.trans hVD⟩) hdis
  let A : (i : Fin m) → Set (Fld (S01.diskWindow (c i) (s i))) :=
    fun i => {h | diskChaos (c i) (s i) h (Metric.ball (c i) (s i / 2)) = 0}
  have hA : ∀ i, MeasurableSet (A i) := fun i =>
    measurableSet_eq_fun
      (diskChaos_eval_measurable (c i) (s i) Metric.isOpen_ball.measurableSet) measurable_const
  have hle : S01.diskLaw z r {h | diskChaos z r h V = 0} ≤
      S01.diskLaw z r (⋂ i, g i ⁻¹' A i) := by
    apply measure_mono_ae
    filter_upwards [hcomp] with h hh
    intro hz
    apply mem_iInter.mpr
    intro i
    change diskChaos (c i) (s i) (g i h) (Metric.ball (c i) (s i / 2)) = 0
    by_contra hn
    have hp := hh i (pos_iff_ne_zero.mpr hn)
    have hb : diskChaos z r h (Metric.ball (c i) (s i)) ≤ diskChaos z r h V :=
      measure_mono (Metric.ball_subset_closedBall.trans (hs i).2)
    exact (ne_of_gt (hp.trans_le hb)) hz
  have he : S01.diskLaw z r (⋂ i, g i ⁻¹' A i) =
      ∏ i, S01.diskLaw z r (g i ⁻¹' A i) :=
    hind.meas_iInter fun i => ⟨A i, hA i, rfl⟩
  have hm : ∀ i, S01.diskLaw z r (g i ⁻¹' A i) =
      S01.diskLaw (0:ℝ) 1 {h | diskChaos 0 1 h (Metric.ball 0 (1 / 2)) = 0} := by
    intro i
    rw [← Measure.map_apply (hg i).1 (hA i), (hg i).2]
    exact seed_failure_scaling hscale (c i) (s i) (hs i).1
  simpa only [he, hm, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using hle

theorem open_positive_ae (hpos : F2_PositiveProbability) (hloc : F2_LocalComparison)
    (hscale : F2_Scaling) (z : ℝ) (r : ℝ) (hr : 0 < r) {V : Set ℝ}
    (hV : IsOpen V) (hVD : V ⊆ Metric.ball z r) (hVn : V.Nonempty) :
    ∀ᵐ h ∂S01.diskLaw z r, 0 < diskChaos z r h V := by
  have ht := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (seed_failure_lt_one hpos)
  have hz : S01.diskLaw z r {h | diskChaos z r h V = 0} = 0 := by
    apply le_antisymm _ bot_le
    exact ge_of_tendsto ht (Eventually.of_forall
      (open_failure_bound hloc hscale z r hr hV hVD hVn))
  simpa only [ae_iff, not_lt, nonpos_iff_eq_zero] using hz

/-- One event works for every open set, by a countable topological basis. -/
theorem F3_FullSupport_from_inputs (hpos : CriticalFK.S32.F2_PositiveProbability)
    (hloc : CriticalFK.S32.F2_LocalComparison) (hscale : CriticalFK.S32.F2_Scaling) :
    CriticalFK.S32.F3_FullSupport := by
  simp only [S32.F3_FullSupport, edgeInterval_eq_ball]
  intro z r hr
  have hB : ∀ B : TopologicalSpace.countableBasis ℝ,
      ∀ᵐ h ∂S01.diskLaw z r,
        (B : Set ℝ) ⊆ Metric.ball z r → 0 < diskChaos z r h B := by
    intro B
    by_cases hBD : (B : Set ℝ) ⊆ Metric.ball z r
    · exact (open_positive_ae hpos hloc hscale z r hr
        (TopologicalSpace.isOpen_of_mem_countableBasis B.property) hBD
        (TopologicalSpace.nonempty_of_mem_countableBasis B.property)).mono fun h hh _ => hh
    · exact ae_of_all _ fun _ hh => (hBD hh).elim
  filter_upwards [ae_all_iff.mpr hB] with h hh
  intro V hV hVD hVn
  obtain ⟨x, hx⟩ := hVn
  obtain ⟨B, hB, _, hBV⟩ :=
    (TopologicalSpace.isBasis_countableBasis ℝ).exists_subset_of_mem_open hx hV
  exact (hh ⟨B, hB⟩ (hBV.trans hVD)).trans_le (measure_mono hBV)

end CriticalFK.P61.Boundary
