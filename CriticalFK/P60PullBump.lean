import CriticalFK.P60ChartBump

noncomputable section
open MeasureTheory Set Filter Topology Metric QuantumZipper LQGMetric
open scoped ENNReal NNReal Classical Distributions

namespace CriticalFK.P60
open IGBlueprint IGBlueprint.Lib
open N76_1Fin N76_1CircleIndex N76_1ZeroWidth N76_1ChartIndex
open GaussianLQG.Realization SmallGammaGeodesics.MeasPair

variable {U V : Window} {F : ℂ → ℂ} {z : ℂ} {r ρ R : ℝ}

theorem eventual_circle_test (hr : 0 < r) (hrρ : r < ρ)
    (hρ : closedBall z ρ ⊆ points V)
    (hR : GaussianLQG.circleMeasure z r (closedBall 0 R)ᶜ = 0) :
    ∀ᶠ n : ℕ in atTop, ∀ w,
      localTest V (bumpMeas n (GaussianLQG.circleMeasure z r) R) w =
        bumpMeas n (GaussianLQG.circleMeasure z r) R w := by
  have hs : Tendsto (fun n : ℕ => (2 : ℝ)⁻¹ ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  filter_upwards [hs.eventually (Iio_mem_nhds (sub_pos.2 hrρ))] with n hn
  have hsup := (circle_bump_support (n := n) hr hR).trans
    ((closedBall_subset_closedBall (by linarith : (2 : ℝ)⁻¹ ^ n + r ≤ ρ)).trans hρ)
  intro w
  exact congrArg (fun φ : PlaneTest => φ w) (localTest_eq hsup)

theorem pull_bumps_tendsto {h : Fld U} (hh : ChartGood h)
    (hF : DifferentiableOn ℂ F (points V)) (hi : InjOn F (points V))
    (hm : MapsTo F (points V) (points U)) (hr : 0 < r) (hrρ : r < ρ)
    (hρ : closedBall z ρ ⊆ points V)
    (hR : GaussianLQG.circleMeasure z r (closedBall 0 R)ᶜ = 0) :
    Tendsto (fun n => pullAdd V F (fun _ => 0) h
      (localTest V (bumpMeas n (GaussianLQG.circleMeasure z r) R))) atTop
      (𝓝 (rawRead h (curve F z r))) := by
  obtain ⟨P, p1, p2, p3, p4⟩ := N4_6FieldCompose.pullAdd_rule hF hi hm
    (continuousOn_const : ContinuousOn (fun _ : ℂ => (0 : ℝ)) (points V))
  let φ : ℕ → Test V := fun n => localTest V (bumpMeas n (GaussianLQG.circleMeasure z r) R)
  have hφ := eventual_circle_test hr hrρ hρ hR
  have hs : ∀ᶠ n in atTop, tsupport (P (φ n) : ℂ → ℝ) ⊆ F '' tsupport (φ n : ℂ → ℝ) := by
    filter_upwards [hφ] with n hn
    exact (N76_1PushedTest.push_properties hF hi (φ n) (P (φ n)) (p1 _) (p4 _)
      (fun a => p3 a _) (fun w => by rw [show φ n w = _ from hn w]; exact bumpMeas_nonneg _ _ _ _)
      (by
        change ∫ w, φ n w = 1
        simp_rw [show ∀ w, φ n w = _ from hn]
        rw [integral_bumpMeas, probReal_univ])).1
  have ht := chart_bumps_tendsto hh hF hi hm hr hrρ hρ hR φ (fun n => P (φ n))
    hφ hs (fun n a => p3 a _)
  convert ht using 1
  funext n
  rw [p2]
  simp [φ]

end CriticalFK.P60
