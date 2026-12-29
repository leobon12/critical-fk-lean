import CriticalFK.P60RegularLimit
import CriticalFK.P60SphereChart

noncomputable section
open MeasureTheory Set Filter Topology Metric QuantumZipper LQGMetric
open scoped ENNReal NNReal Classical Distributions
namespace CriticalFK.P60
open IGBlueprint IGBlueprint.Lib N76_1Fin
open SmallGammaGeodesics.MeasPair

variable {U V : Window} {F : ℂ → ℂ} {z : ℂ} {r t R : ℝ}

theorem pull_limit {g h : Fld U} {k : Fld V} {a b : ℂ → ℝ}
    (hg : ChartGood g) (ha : LocallyIntegrableOn a (points U))
    (hac : ContinuousOn (fun w => a (F w)) (points V))
    (hb : ContinuousOn b (points V)) (hh : h = g + regular U a)
    (hk : PullAdd F b h k) (hF : DifferentiableOn ℂ F (points V))
    (hi : InjOn F (points V)) (hm : MapsTo F (points V) (points U))
    (A : AnalyticCircles F z r) (ht : 0 < t) (htδ : t ≤ A.delta) (hr : 0 < r)
    (hKV : cthickening t (sphere z r) ⊆ points V)
    (hR : GaussianLQG.circleMeasure z r (closedBall 0 R)ᶜ = 0) :
    ∃ L : ℝ, Tendsto (fun n => k (localTest V
      (bumpMeas n (GaussianLQG.circleMeasure z r) R))) atTop (𝓝 L) := by
  obtain ⟨P, p1, _, p3, p4⟩ := N4_6FieldCompose.pullAdd_rule hF hi hm hb
  let φ : ℕ → Test V := fun n => localTest V (bumpMeas n (GaussianLQG.circleMeasure z r) R)
  have hV : sphere z r ⊆ points V := (self_subset_cthickening _).trans hKV
  have hφ : ∀ᶠ n in atTop, ∀ w, φ n w = bumpMeas n (GaussianLQG.circleMeasure z r) R w :=
    (circle_test_eventually hr hV hR).mono fun n hn w => congrArg (fun q : PlaneTest => q w) hn
  have hs : ∀ᶠ n in atTop, tsupport (P (φ n) : ℂ → ℝ) ⊆ F '' tsupport (φ n : ℂ → ℝ) := by
    filter_upwards [hφ] with n hn
    exact (N76_1PushedTest.push_properties hF hi (φ n) (P (φ n)) (p1 _) (p4 _)
      (fun a => p3 a _) (fun w => by rw [hn]; exact bumpMeas_nonneg _ _ _ _)
      (by simp_rw [hn]; rw [integral_bumpMeas, probReal_univ])).1
  obtain ⟨L, hL⟩ := family_bumps_tendsto hg A ht htδ hr hF hi hKV (hm.mono_left hKV)
    hR φ (fun n => P (φ n)) hφ hs (fun n a => p3 a _)
  obtain ⟨M, hM⟩ := regular_bumps_tendsto (hac.add hb) hr hV hR φ hφ
  refine ⟨L + M, (hL.add hM).congr' (Eventually.of_forall fun n => ?_)⟩
  obtain ⟨ψ, hψs, hψ, hkφ⟩ := hk (φ n)
  have he : ψ = P (φ n) := by
    ext y
    by_cases hy : y ∈ F '' points V
    · obtain ⟨w, hw, rfl⟩ := hy
      exact mul_right_cancel₀ (pow_ne_zero _ (norm_ne_zero_iff.2
        (CA.deriv_ne_zero_of_injOn V.isOpen hF hi hw)))
        ((hψ w hw).trans (p4 (φ n) w hw).symm)
    · rw [image_eq_zero_of_notMem_tsupport (fun h => hy (hψs h)),
        image_eq_zero_of_notMem_tsupport (fun h => hy (p1 _ h))]
  change g (P (φ n)) + (∫ w, (a (F w) + b w) * φ n w) = k (φ n)
  rw [hkφ, he, hh, ContinuousLinearMap.add_apply, N25_2.regular_apply ha, p3]
  rw [show (fun w => (a (F w) + b w) * φ n w) =
    (fun w => a (F w) * φ n w + b w * φ n w) from funext fun w => add_mul _ _ _,
    integral_add (N4_6FieldCompose.integrable_mul_test hac _) (N4_6FieldCompose.integrable_mul_test hb _)]
  exact (add_assoc _ _ _).symm

theorem sphereChart_patch {h : PlaneField} (hh : SphereChart h) (n : ℕ) :
    ∃ (g : Fld (chartBall n)) (b : ℂ → ℝ), ChartGood g ∧
      LocallyIntegrableOn b (points (chartBall n)) ∧
      ContinuousOn b (points (chartBall n) ∩ {0}ᶜ) ∧
      restrictField (chartBall n) h = g + regular (chartBall n) b := by
  obtain ⟨g, b, hg, hb, hbc, rfl⟩ := hh
  obtain ⟨g', a, hg', ha, he⟩ := hg n
  have hal : LocallyIntegrableOn a (points (chartBall n)) := ha.locallyIntegrableOn (chartBall n).isOpen.measurableSet
  refine ⟨g', fun w => a w + b w, hg', hal.add (hb.locallyIntegrableOn _),
    (ha.mono inter_subset_left).add (hbc.mono inter_subset_right), ?_⟩
  rw [MoT.S03S2.rest_add le_top, MoT.S03S2.rest_reg le_top (hb.locallyIntegrableOn _), he,
    MoT.S03S2.reg_add hal (hb.locallyIntegrableOn _), add_assoc]

end CriticalFK.P60
