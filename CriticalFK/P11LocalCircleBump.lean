import CriticalFK.P11PushedCircle
import Mathlib.Topology.TietzeExtension

noncomputable section
open Set MeasureTheory Filter Topology Metric QuantumZipper IGBlueprint
open scoped Classical
namespace CriticalFK.P11
open LQGMetric.CircleAvg
open IGBlueprint.Lib IGBlueprint.Lib.N76_1Fin
open N76_1CircleIndex N76_1ZeroWidth N76_1CirclePatch

/-- The actual mollified circle test, retyped to its local window. -/
def localCircleBump (V : Window) (n : ℕ) (z : ℂ) (r : ℝ) : Test V :=
  if hs : tsupport (circBump n z r : ℂ → ℝ) ⊆ points V then
    ⟨circBump n z r, (circBump n z r).contDiff, (circBump n z r).hasCompactSupport, hs⟩
  else 0

theorem localCircleBump_eq {V : Window} {n : ℕ} {z : ℂ} {r ρ : ℝ}
    (hr : 0 ≤ r) (hn : r + bumpRadius n ≤ ρ) (hρ : closedBall z ρ ⊆ points V) :
    (localCircleBump V n z r : ℂ → ℝ) = circBump n z r := by
  have hs := (circle_bump_support n z hr).trans ((closedBall_subset_closedBall hn).trans hρ)
  simp only [localCircleBump, dite_eq_left hs]
  rfl

theorem localCircleBump_eventually {V : Window} {z : ℂ} {r ρ : ℝ}
    (hr : 0 ≤ r) (hrρ : r < ρ) (hρ : closedBall z ρ ⊆ points V) :
    ∀ᶠ n in atTop, (localCircleBump V n z r : ℂ → ℝ) = circBump n z r := by
  filter_upwards [bump_radius_tendsto.eventually (Iio_mem_nhds (sub_pos.2 hrρ))] with n hn
  exact localCircleBump_eq hr (by linarith) hρ

theorem localCircleBump_continuous_average {V : Window} {b : ℂ → ℝ}
    (hb : ContinuousOn b (points V)) {z : ℂ} {r ρ : ℝ}
    (hr : 0 < r) (hrρ : r < ρ) (hρ : closedBall z ρ ⊆ points V) :
    Tendsto (fun n => ∫ w, b w * localCircleBump V n z r w) atTop
      (𝓝 (Real.circleAverage b z r)) := by
  let f : C(closedBall z ρ, ℝ) := ⟨fun w => b w.val,
    continuousOn_iff_continuous_domRestrict.1 (hb.mono hρ)⟩
  obtain ⟨G, hG⟩ := f.exists_restrict_eq isClosed_closedBall
  have hGe : ∀ w ∈ closedBall z ρ, G w = b w := fun w hw =>
    congrArg (fun q : C(closedBall z ρ, ℝ) => q ⟨w, hw⟩) hG
  have hcircle : Real.circleAverage G z r = Real.circleAverage b z r := by
    apply Real.circleAverage_congr_sphere
    intro w hw
    rw [abs_of_pos hr] at hw
    exact hGe w (closedBall_subset_closedBall hrρ.le (sphere_subset_closedBall hw))
  rw [← hcircle]
  apply (tendsto_mollAvg_ofCont G r z).congr'
  filter_upwards [bump_radius_tendsto.eventually (Iio_mem_nhds (sub_pos.2 hrρ))] with n hn
  rw [mollAvg_eq, LQGMetric.ofCont_apply]
  have he := localCircleBump_eq hr.le (show r + bumpRadius n ≤ ρ by linarith) hρ
  apply integral_congr_ae
  apply ae_of_all
  intro w
  change circBump n z r w * G w = b w * localCircleBump V n z r w
  rw [congrFun he w]
  by_cases hw : w ∈ closedBall z ρ
  · rw [hGe w hw, mul_comm]
  · have hz : circBump n z r w = 0 := image_eq_zero_of_notMem_tsupport fun hs =>
      hw ((closedBall_subset_closedBall (show r + bumpRadius n ≤ ρ by linarith))
        (circle_bump_support n z hr.le hs))
    rw [hz, zero_mul, mul_zero]

attribute [local irreducible] ChartGood rawRead curve localCircleBump

theorem localCircleBump_pushed_tendsto {U V : Window} {F : ℂ → ℂ} {h : Fld U}
    (hh : ChartGood h) (hF : DifferentiableOn ℂ F (points V)) (hi : InjOn F (points V))
    (hm : MapsTo F (points V) (points U)) {P : Test V → Test U}
    (p1 : ∀ φ, tsupport (P φ : ℂ → ℝ) ⊆ F '' points V)
    (p3 : ∀ (a : ℂ → ℝ) (φ : Test V), ∫ y, a y * P φ y = ∫ w, a (F w) * φ w)
    (p4 : ∀ (φ : Test V), ∀ w ∈ points V, P φ (F w) * ‖deriv F w‖ ^ 2 = φ w)
    {z : ℂ} {r ρ : ℝ} (hr : 0 < r) (hrρ : r < ρ) (hρ : closedBall z ρ ⊆ points V) :
    Tendsto (fun n => h (P (localCircleBump V n z r))) atTop
      (𝓝 (rawRead h (curve F z r))) := by
  let δ := (ρ - r) / 2
  have hδ : 0 < δ := half_pos (sub_pos.2 hrρ)
  have hδr : δ + r < ρ := by dsimp [δ]; linarith
  have hd (a : closedBall (0 : ℂ) δ) : (z + a.val, r) ∈ circleDomain V := by
    refine ⟨hr, (ball_in ?_).trans hρ⟩
    rw [add_sub_cancel_left]
    linarith [mem_closedBall_zero_iff.1 a.property]
  have hc := rawRead_cont hh hF hi hm
  have hco : Continuous (fun a : closedBall (0 : ℂ) δ => rawRead h (curve F (z + a.val) r)) :=
    hc.comp_continuous (by fun_prop) hd
  have h0 : (z, r) ∈ circleDomain V :=
    ⟨hr, (closedBall_subset_closedBall hrρ.le).trans hρ⟩
  rw [Metric.tendsto_atTop']
  intro ε hε
  obtain ⟨η, hη, hu⟩ := Metric.continuousOn_iff.1 hc _ h0 (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (bump_radius_tendsto.eventually
    (Iio_mem_nhds (lt_min hδ hη)))
  refine ⟨N, fun n hn => ?_⟩
  have hn' := hN n hn.le
  have hnδ : bumpRadius n ≤ δ := (hn'.trans_le (min_le_left _ _)).le
  have hnη : bumpRadius n < η := hn'.trans_le (min_le_right _ _)
  have he := localCircleBump_eq hr.le (show r + bumpRadius n ≤ ρ by linarith) hρ
  have hφ0 : ∀ w, 0 ≤ localCircleBump V n z r w := by
    intro w
    rw [congrFun he w]
    exact circle_bump_nonneg n z r w
  have hφ1 : ∫ w, localCircleBump V n z r w = 1 := by rw [he]; exact integral_circBump n z r
  have hpush := N76_1PushedTest.push_properties hF hi _ _ (p1 _) (p4 _)
    (fun a => p3 a _) hφ0 hφ1
  rw [pushed_circle_pairing hh hF hi hm hr hδ hδr hρ hnδ _ (congrFun he) _
    hpush.2.1 hpush.1 (fun a => p3 a _), Real.dist_eq]
  have := bumpOnDisk_probability hnδ
  apply lt_of_le_of_lt (avg_close hco.aestronglyMeasurable ?_) (show ε / 2 < ε by linarith)
  filter_upwards [bumpOnDisk_ae hnδ] with a ha
  apply (hu (z + a.val, r) (hd a) ?_).le
  rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_eq_norm, add_sub_cancel_left]
  exact ha.trans_lt hnη

end CriticalFK.P11
