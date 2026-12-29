import CriticalFK.F02SectionThreeContinuation
import CriticalFK.F02SectionThreeTransfer
import CriticalFK.F02SecondDerivative

/-! Formula (3.1a) from the named Section 3 inputs. The critical disk
finiteness clause supplies convergence of the series on the unit disc;
all contour, continuation-gluing and coefficient steps are proved here. -/
noncomputable section
open Complex Set Metric Filter
open scoped Topology
namespace CriticalFK.F02

theorem diskSeries_coefficient_limit
    (hfin : S03.diskPartition 2 S03.X ≠ ⊤)
    (h36 : S03.E3_6) (hcore : S03.U3_core) :
    Tendsto (fun n => coefficient S03.G n*(n : ℂ)^2*(Real.log n : ℂ)^2)
      atTop (𝓝 (4*(Real.pi : ℂ)^2)) := by
  obtain ⟨R, θ, F, hR, hθ, hθ', hF, heF, hlim⟩ :=
    diskSeries_indented_continuation hfin h36 hcore
  have hF2 := (hF.analyticOnNhd (isOpen_deltaDomain hθ)).deriv.deriv.differentiableOn
  have ht := second_derivative_coefficient_limit
    (transfer_log_inverse_square hR hθ hθ' hF2 hlim)
  exact ht.congr (fun n => by rw [coefficient_congr_unitBall heF n])

theorem E3_1a_of (h32 : S03.E3_2) (h36 : S03.E3_6)
    (hcore : S03.U3_core) (hcritical : S03.U3_criticalDisk) : S03.E3_1a := by
  have hfin := (hcritical.1 2).2.1
  have ht := diskSeries_coefficient_limit hfin h36 hcore
  have ht' : Tendsto (fun n : ℕ => S03.normalizedZ n/2 * (n : ℝ)^2 * Real.log n^2)
      atTop (𝓝 (4*Real.pi^2)) := by
    have hh := (Complex.continuous_re.tendsto _).comp ht
    have hval : (4*(Real.pi : ℂ)^2).re = 4*Real.pi^2 := by norm_cast
    rw [hval] at hh
    apply hh.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    dsimp only [Function.comp_def]
    rw [coefficient_diskSeries hfin n, diskSeriesCoefficient_eq h32 hn]
    norm_cast
  have hc : 4*Real.pi^2 ≠ 0 := by positivity
  have hq := ht'.div_const (4*Real.pi^2)
  rw [div_self hc] at hq
  unfold S03.E3_1a
  apply hq.congr
  intro n
  ring

#print axioms E3_1a_of

end CriticalFK.F02
