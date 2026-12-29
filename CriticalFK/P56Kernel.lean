import CriticalFK.P40DiskProcess
import CriticalFK.P40LogLimit
import IGBlueprint.Lib.N76_1CircleCovariance
import LQGMetric.Papers.GM.S2.SpatialIndepMV

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric IGBlueprint LQGMetric
open IGBlueprint.Lib MoT.S03F1 MoT.S03A1A

namespace CriticalFK.P56

theorem integral_harmonic_circleTest {U : Window} {g : ℂ → ℝ}
    (hg : InnerProductSpace.HarmonicOnNhd g (points U))
    {x : ℂ} {r : ℝ} {n : ℕ} (hr : 0 < r)
    (hx : closedBall x (r + ((n : ℝ) + 1)⁻¹) ⊆ points U) :
    (∫ w, g w * circleTest (U := U) x r n w) = g x := by
  simp_rw [N76_1Fin.circleTest_apply hr hx]
  rw [← integral_add_left_eq_self
    (fun w => g w * N76_1CircleRead.circleKernel ((n : ℝ) + 1)⁻¹ (x,r) w) x]
  simp_rw [N76_1CircleCovariance.circleKernel_translate _ _ x, add_sub_cancel_left]
  rw [GM.integral_mul_radial_of_harmonic U.isOpen hg hx
    (N76_1CircleRead.circleKernel_smooth (by positivity) _).continuous ?_
    (N76_1CenteredCircles.circleKernel_centered_rotate _ _),
    N76_1Fin.integral_circleKernel (by positivity), mul_one]
  intro y hy
  apply image_eq_zero_of_notMem_tsupport
  intro h
  have hh := N76_1CircleRead.circleKernel_support
    (by positivity : 0 < ((n : ℝ) + 1)⁻¹) (0,r) h
  simp only [mem_closedBall, dist_zero_right, abs_of_pos hr] at hh
  exact (not_le_of_gt hy) hh

theorem disk_test_cov_exact (a : ℂ) (R : ℝ) {x y : ℂ} {r s : ℝ} {n : ℕ}
    (hr : 0 < r) (hs : 0 < s)
    (hx : closedBall x (r + ((n : ℝ) + 1)⁻¹) ⊆ points (S01.diskWindow a R))
    (hy : closedBall y (s + ((n : ℝ) + 1)⁻¹) ⊆ points (S01.diskWindow a R)) :
    QuantumZipper.zeroGFFTestCov (points (S01.diskWindow a R))
      (circleTest (U := S01.diskWindow a R) x r n) (circleTest (U := S01.diskWindow a R) y s n) =
      logCov (circleTest (U := S01.diskWindow a R) x r n)
        (circleTest (U := S01.diskWindow a R) y s n) - zbg a R x y := by
  let p := circleTest (U := S01.diskWindow a R) x r n
  let q := circleTest (U := S01.diskWindow a R) y s n
  have hi := ((split_zb a R).ker.int p q).sub ((ker_kerC (S01.diskWindow a R)).int p q)
  have he : (fun v : ℂ × ℂ => zbK a R v.1 v.2 * p v.1 * q v.2 -
      kerC v.1 v.2 * p v.1 * q v.2) =
      (fun v : ℂ × ℂ => -zbg a R v.1 v.2 * p v.1 * q v.2) := by
    funext v; simp only [zbK_eq, kerC]; ring
  have hi' : Integrable (fun v : ℂ × ℂ => -zbg a R v.1 v.2 * p v.1 * q v.2)
      (volume.prod volume) := hi.congr (ae_of_all _ fun v => congrFun he v)
  have hc : (∫ v : ℂ × ℂ, -zbg a R v.1 v.2 * p v.1 * q v.2 ∂volume.prod volume) =
      -zbg a R x y := by
    rw [integral_prod _ hi']
    have hinner : ∀ w, (∫ v, -zbg a R w v * p w * q v) = -zbg a R w y * p w := by
      intro w
      by_cases hw : p w = 0
      · simp [hw]
      have hwU := p.tsupport_subset (subset_closure hw)
      simp_rw [mul_right_comm (-zbg a R w _) (p w)]
      rw [integral_mul_const]
      congr 1
      simp_rw [zbg_symm a R w]
      exact integral_harmonic_circleTest ((split_zb a R).harm w hwU) hs hy
    simp_rw [hinner]
    exact integral_harmonic_circleTest
      ((split_zb a R).harm y (hy (mem_closedBall_self (by positivity)))) hr hx
  have hdiff : QuantumZipper.zeroGFFTestCov (points (S01.diskWindow a R)) p q - logCov p q =
      -zbg a R x y := by
    erw [P40.disk_test_cov, ← pair_logCov, pair_prod (split_zb a R).ker,
      pair_prod (ker_kerC (S01.diskWindow a R)),
      ← integral_sub ((split_zb a R).ker.int p q) ((ker_kerC (S01.diskWindow a R)).int p q), he, hc]
  change QuantumZipper.zeroGFFTestCov (points (S01.diskWindow a R)) p q = _
  linarith

theorem disk_circle_cov_exact (a : ℂ) (R : ℝ) {x y : ℂ} {r s : ℝ}
    (hr : 0 < r) (hs : 0 < s)
    (hx : closedBall x r ⊆ points (S01.diskWindow a R))
    (hy : closedBall y s ⊆ points (S01.diskWindow a R)) :
    cov[fun h => quantumCircle h x r, fun h => quantumCircle h y s; S01.diskLaw a R] =
      -CircleAvg.circCov x r y s - zbg a R x y := by
  apply tendsto_nhds_unique (P40.disk_circle_cov_limit a R hr hs hx hy)
  apply ((P40.tendsto_logCov_circleTest hr hs hx hy).sub_const (zbg a R x y)).congr'
  filter_upwards [N76_1Fin.eventually_ball hr hx, N76_1Fin.eventually_ball hs hy] with n hn hn'
  exact (disk_test_cov_exact a R hr hs hn hn').symm

end CriticalFK.P56
