import CriticalFK.P60CompactPair
import CriticalFK.ST4Named
import CriticalFK.S01StatementsLocalLaws
import MoT.S03S2B
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped Classical ENNReal

namespace CriticalFK.P60

open LQGMetric.CircleAvg

theorem pinnedAC_lift {P : Measure PlaneField} {U V : Window} {ρ : Test V}
    (h : S01.PinnedAC (P.map (restrictField U)) V ρ) : S01.PinnedAC P V ρ := by
  refine ⟨le_top, h.2.1, ?_⟩
  have hm : Measurable (fun g : Fld U => S01.pin ρ (restrictField V g)) :=
    Lib.N25_2.measurable_shiftMap.comp
      ((Lib.N2_3R.measurable_restrictField h.1).prodMk
        ((LQGMetric.measurable_distOn_apply ρ).comp
          (Lib.N2_3R.measurable_restrictField h.1)).neg)
  have he : (P.map (restrictField U)).map (fun g => S01.pin ρ (restrictField V g)) =
      P.map (fun g => S01.pin ρ (restrictField V g)) := by
    rw [Measure.map_map hm (Lib.N2_3R.measurable_restrictField le_top)]
    congr 1
    funext g
    dsimp only [Function.comp_def]
    rw [Lib.N21_2Fin.restrict_restrict h.1 le_top]
  rw [← he]
  exact h.2.2

theorem localAC_points {P : Measure PlaneField} {U : Window}
    (h : S01.LocalAC U (P.map (restrictField U))) :
    ∀ x ∈ points U, ∃ (V : Window) (ρ : Test V),
      x ∈ points V ∧ S01.PinnedAC P V ρ := by
  obtain ⟨V, ρ, hcover, hac⟩ := h
  intro x hx
  rw [hcover, mem_iUnion] at hx
  obtain ⟨n, hn⟩ := hx
  exact ⟨V n, ρ n, hn, pinnedAC_lift (hac n ⟨x, hn⟩).1⟩

theorem circle_on_localAC {P : Measure PlaneField} {U : Window}
    (h : S01.LocalAC U (P.map (restrictField U))) {z : ℂ} {r : ℝ}
    (hr : 0 < r) (hz : Metric.sphere z r ⊆ points U) :
    ∀ᵐ g ∂P, Tendsto (fun n => mollAvg g n z r) atTop
      (𝓝 (LQGMetric.circleAvg g r z)) := by
  have hs : GaussianLQG.circleMeasure z r (Metric.sphere z r)ᶜ = 0 := by
    have he : ∀ᵐ x ∂GaussianLQG.circleMeasure z r, x ∈ Metric.sphere z r := by
      rw [GaussianLQG.circleMeasure_eq_circMeas]
      filter_upwards [LQGDimension.Coupling.ae_circMeas z r] with x hx
      simpa only [Metric.mem_sphere, dist_eq_norm, abs_of_pos hr] using hx
    exact ae_iff.mp he
  have hc := pairConverges_compact (localAC_points h)
    (GaussianLQG.isRegular_circleMeasure z hr) (isCompact_sphere z r) hz hs
  filter_upwards [hc] with g ⟨a, ha⟩
  have he : ∀ n, (∫ x, g (LQGMetric.bumpTest n x) ∂GaussianLQG.circleMeasure z r) =
      mollAvg g n z r := fun n => GaussianLQG.integral_circleMeasure z r
        (((map_continuous g).comp (LQGMetric.continuous_bumpTest n)).aestronglyMeasurable)
  have ht : Tendsto (fun n => mollAvg g n z r) atTop (𝓝 a) := ha.congr he
  rwa [circleAvg_eq_of_tendsto ht]

theorem measurable_mollAvg (n : ℕ) (r : ℝ) :
    Measurable (fun p : PlaneField × ℂ => mollAvg p.1 n p.2 r) := by
  have hm : Measurable fun q : (PlaneField × ℂ) × ℝ =>
      q.1.1 (LQGMetric.bumpTest n (circleMap q.1.2 r q.2)) := by
    refine (LQGMetric.measurable_apply_bumpTest n).comp
      ((measurable_fst.comp measurable_fst).prodMk
        (show Measurable (fun q : (PlaneField × ℂ) × ℝ => circleMap q.1.2 r q.2) from ?_))
    unfold circleMap
    fun_prop
  have ht := (hm.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Ioc 0 (2 * Real.pi)))).const_smul (2 * Real.pi)⁻¹
  convert ht.measurable using 1
  funext p
  simp only [mollAvg, Real.circleAverage_def,
    intervalIntegral.integral_of_le Real.two_pi_pos.le]
  rfl

theorem circle_ae_centres {P : Measure PlaneField} [SFinite P] {U : Window}
    (h : S01.LocalAC U (P.map (restrictField U))) {r : ℝ} (hr : 0 < r)
    (hU : ∀ᵐ z ∂(volume : Measure ℂ), Metric.sphere z r ⊆ points U) :
    ∀ᵐ g ∂P, ∀ᵐ z ∂(volume : Measure ℂ),
      Tendsto (fun n => mollAvg g n z r) atTop (𝓝 (LQGMetric.circleAvg g r z)) := by
  have hE : MeasurableSet {p : PlaneField × ℂ |
      ∃ a : ℝ, Tendsto (fun n => mollAvg p.1 n p.2 r) atTop (𝓝 a)} :=
    measurableSet_exists_tendsto (fun n => measurable_mollAvg n r)
  have hh : ∀ᵐ g ∂P, ∀ᵐ z ∂(volume : Measure ℂ),
      ∃ a : ℝ, Tendsto (fun n => mollAvg g n z r) atTop (𝓝 a) := by
    apply (Measure.ae_ae_comm hE).2
    filter_upwards [hU] with z hz
    exact (circle_on_localAC h hr hz).mono fun g hg => ⟨_, hg⟩
  filter_upwards [hh] with g hg
  filter_upwards [hg] with z ⟨a, ha⟩
  rwa [circleAvg_eq_of_tendsto ha]

theorem circle_avoids_marks (r : ℝ) :
    ∀ᵐ z ∂(volume : Measure ℂ), Metric.sphere z r ⊆ points S01.sampledPlaneWindow := by
  have h0 : ∀ᵐ z ∂(volume : Measure ℂ), z ∉ Metric.sphere (0 : ℂ) r :=
    (ae_iff.mpr (by simpa only [not_not, ofPred_mem_eq] using (volume : Measure ℂ).addHaar_sphere (0 : ℂ) r))
  have h1 : ∀ᵐ z ∂(volume : Measure ℂ), z ∉ Metric.sphere (1 : ℂ) r :=
    (ae_iff.mpr (by simpa only [not_not, ofPred_mem_eq] using (volume : Measure ℂ).addHaar_sphere (1 : ℂ) r))
  filter_upwards [h0, h1] with z hz0 hz1
  intro x hx
  change x ∈ interior ({0, 1} : Set ℂ)ᶜ
  rw [IsOpen.interior_eq (Set.toFinite ({0, 1} : Set ℂ)).isClosed.isOpen_compl]
  simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff]
  rintro (rfl | rfl)
  · exact hz0 (by simpa only [Metric.mem_sphere, dist_comm] using hx)
  · exact hz1 (by simpa only [Metric.mem_sphere, dist_comm] using hx)

theorem CriticalReadingsPcrit_of (h9 : S01.P2_9) : ST4.CriticalReadingsPcrit := by
  have hf : Measurable (fun s : ST2.State => ST2.localField 2 s.1) :=
    (MoT.S03S2.meas_add ST2.measurable_scalarPlane measurable_const).comp
      continuous_fst.measurable
  let P := (ST2.Pcrit : Measure ST2.State).map (fun s => ST2.localField 2 s.1)
  have : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance
  have hP : S01.LocalAC S01.sampledPlaneWindow
      (P.map (restrictField S01.sampledPlaneWindow)) := by
    have he : P.map (restrictField S01.sampledPlaneWindow) = S01.sampledPlaneLaw := by
      dsimp only [P]
      rw [Measure.map_map (Lib.N2_3R.measurable_restrictField le_top) hf]
      rfl
    rw [he]
    exact h9.1
  intro r hr
  exact ae_of_ae_map hf.aemeasurable (circle_ae_centres hP hr (circle_avoids_marks r))

end CriticalFK.P60
