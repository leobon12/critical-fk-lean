import CriticalFK.P40PlaneBridge
import IGBlueprint.Lib.N79_1ImageAe
import LQGMetric.Papers.CONF.S3D112M4

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric IGBlueprint LQGMetric LQGMetric.CircleAvg
open IGBlueprint.Lib
namespace CriticalFK.P40

/-- Regard a plane test supported in a window as a test on that window. -/
def localTest (V : Window) (p : TestC) (hp : tsupport (p : ℂ → ℝ) ⊆ points V) : Test V :=
  ⟨p, p.contDiff, p.hasCompactSupport, hp⟩

lemma restrict_plane_eval (V : Window) (h : PlaneField) (p : TestC)
    (hp : tsupport (p : ℂ → ℝ) ⊆ points V) :
    restrictField V h (localTest V p hp) = h p := by
  rw [N2_3R.restrictField_apply le_top]
  congr 1
  ext x
  exact Classical.epsilon_spec (show ∃ q : Test (⊤ : Window),
    ∀ x, q x = localTest V p hp x from ⟨p, fun _ => rfl⟩) x

lemma restrict_circle_eval {U : Window} (h : PlaneField) {z : ℂ} {r : ℝ} {n : ℕ}
    (hr : 0 < r) (hn : closedBall z (r + ((n : ℝ) + 1)⁻¹) ⊆ points U) :
    restrictField U h (circleTest (U := U) z r n) = h (circleTest (U := ⊤) z r n) := by
  rw [N2_3R.restrictField_apply le_top]
  congr 1
  ext x
  have he : ∀ x, circleTest (U := ⊤) z r n x = circleTest (U := U) z r n x := by
    intro x
    rw [N76_1Fin.circleTest_apply hr (subset_univ _), N76_1Fin.circleTest_apply hr hn]
  exact (Classical.epsilon_spec (show ∃ q : Test (⊤ : Window),
    ∀ x, q x = circleTest (U := U) z r n x from ⟨_, he⟩) x).trans (he x).symm

lemma restrict_restrict {U V : Window} (hVU : V ≤ U) (h : PlaneField) :
    restrictField V (restrictField U h) = restrictField V h := by
  rw [N25_2.restrictField_eq hVU, N25_2.restrictField_eq le_top,
    N25_2.restrictField_eq le_top, N25_2.restrictDist_restrictDist hVU le_top]

lemma pin_eq_pairing {V : Window} (ρ : Test V) {h H : PlaneField}
    (he : S01.pin ρ (restrictField V h) = S01.pin ρ (restrictField V H)) :
    ∃ c : ℝ, ∀ p : TestC, tsupport (p : ℂ → ℝ) ⊆ points V →
      (∫ x, p x) = 1 → h p = H p + c := by
  refine ⟨restrictField V h ρ - restrictField V H ρ, fun p hp hm => ?_⟩
  have ht := congrArg (fun g : Fld V => g (localTest V p hp)) he
  simp only [S01.pin, N25_2Pin.shift_apply, restrict_plane_eval] at ht
  have hm' : mass (localTest V p hp) = 1 := hm
  rw [hm', mul_one, mul_one] at ht
  linarith

lemma eventually_circBump_support {V : Window} {z : ℂ} {r : ℝ} (hr : 0 < r)
    (hb : closedBall z r ⊆ points V) :
    ∀ᶠ n in atTop, tsupport (circBump n z r : ℂ → ℝ) ⊆ points V := by
  obtain ⟨η, hη, hηV⟩ := (isCompact_closedBall z r).exists_thickening_subset_open V.isOpen hb
  obtain ⟨N, hN⟩ := LQGMetric.CONF.exists_circBump_supp hr z sphere_subset_closedBall hη
  exact (eventually_ge_atTop N).mono fun n hn => (hN n hn).trans hηV

/-- Equality of pinned restrictions transfers the two literal limits with one common constant. -/
lemma circle_eq_of_pin {U V : Window} (hVU : V ≤ U) (ρ : Test V) {h H : PlaneField}
    (he : S01.pin ρ (restrictField V h) = S01.pin ρ (restrictField V H))
    (hH : PlaneCircleGood H) {z : ℂ} {r : ℝ} (hr : 0 < r)
    (hb : closedBall z r ⊆ points V) :
    quantumCircle (restrictField U h) z r = circleAvg h r z := by
  obtain ⟨c, hc⟩ := pin_eq_pairing ρ he
  have hq : Tendsto (fun n => circleTerm (restrictField U h) z r n) atTop
      (𝓝 (circleAvg H r z + c)) := by
    refine ((hH z r hr).1.add_const c).congr' ?_
    filter_upwards [N76_1Fin.eventually_ball hr hb] with n hn
    have hnU : closedBall z (r + ((n : ℝ) + 1)⁻¹) ⊆ points U := hn.trans hVU
    have hs : tsupport (circleTest (U := ⊤) z r n : ℂ → ℝ) ⊆ points V :=
      (circleTest_support hr (subset_univ _)).trans hn
    rw [circleTerm, if_pos ⟨hr, hnU⟩, restrict_circle_eval h hr hnU]
    exact (hc _ hs (circleTest_mass hr (subset_univ _)).2).symm
  have ha : Tendsto (fun n => mollAvg h n z r) atTop (𝓝 (circleAvg H r z + c)) := by
    refine ((hH z r hr).2.add_const c).congr' ?_
    filter_upwards [eventually_circBump_support hr hb] with n hn
    rw [mollAvg_eq, mollAvg_eq]
    exact (hc _ hn (integral_circBump n z r)).symm
  exact (N76_1CirclePatch.scalarLimit_eq hq).trans (circleAvg_eq_of_tendsto ha).symm

end CriticalFK.P40
