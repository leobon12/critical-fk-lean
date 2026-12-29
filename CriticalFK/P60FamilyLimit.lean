import CriticalFK.P60CurveFamily
import CriticalFK.P60LocalPair
import QuantumZipper.Proofs.GFF.K3.HarmonicPart

noncomputable section
open MeasureTheory Set Filter Topology Metric QuantumZipper LQGMetric
open scoped ENNReal NNReal Classical Distributions
namespace CriticalFK.P60
open IGBlueprint IGBlueprint.Lib N76_1Fin N76_1CircleIndex N76_1ZeroWidth
open GaussianLQG.Realization SmallGammaGeodesics.MeasPair

variable {U V : Window} {F : ℂ → ℂ} {z : ℂ} {r t R : ℝ} {n : ℕ}

theorem circleMeasure_sphere (hr : 0 < r) :
    GaussianLQG.circleMeasure z r (sphere z r)ᶜ = 0 := by
  apply ae_iff.mp
  rw [GaussianLQG.circleMeasure_eq_circMeas]
  filter_upwards [LQGDimension.Coupling.ae_circMeas z r] with x hx
  simpa only [mem_sphere, dist_eq_norm, abs_of_pos hr] using hx

theorem turn_integral (b : Bool) {f : ℂ → ℝ} (hf : Measurable f) :
    ∫ u, f (turn b u) ∂circleUnif 0 1 = ∫ u, f u ∂circleUnif 0 1 := by
  cases b
  · rfl
  · exact K3.integral_circleUnif_conj hf

theorem family_pushed_average (A : AnalyticCircles F z r)
    (hF : DifferentiableOn ℂ F (points V)) (hr : 0 < r)
    (ht : 0 < t) (htδ : t ≤ A.delta)
    (hK : cthickening t (sphere z r) ⊆ points V) (hn : (2 : ℝ)⁻¹ ^ n ≤ t)
    (hR : GaussianLQG.circleMeasure z r (closedBall 0 R)ᶜ = 0)
    (φ : Test V) (hφ : ∀ w, φ w = bumpMeas n (GaussianLQG.circleMeasure z r) R w)
    (ψ : Test U) (hp : ∀ a : ℂ → ℝ, ∫ w, a w * ψ w = ∫ w, a (F w) * φ w)
    {a : ℂ → ℝ} (ha : Measurable a) {C : ℝ} (hC : ∀ w, ‖a w‖ ≤ C) :
    ∫ w, a w * ψ w =
      ∫ p, a (familyEval A ht.le htδ p) ∂(diskBump t n).prod (circleUnif 0 1) := by
  haveI := diskBump_probability ht hn
  let Fm : ℂ → ℂ := (points V).piecewise F fun _ => 0
  have hFm : Measurable Fm := ContinuousOn.measurable_piecewise hF.continuousOn
    continuousOn_const V.isOpen.measurableSet
  have hFe : ∀ w ∈ points V, Fm w = F w := fun w hw => piecewise_eq_of_mem _ _ _ hw
  have he : ∫ w, a (F w) * φ w =
      ∫ w, bumpMeas n (GaussianLQG.circleMeasure z r) R w * a (Fm w) := by
    apply integral_congr_ae (ae_of_all _ fun w => ?_)
    rw [← hφ]
    by_cases hw : w ∈ points V
    · rw [hFe w hw, mul_comm]
    · have h0 : φ w = 0 := image_eq_zero_of_notMem_tsupport fun h => hw (φ.tsupport_subset h)
      rw [h0, zero_mul, mul_zero]
  rw [hp, he, integral_mul_bumpMeas n hR, ← moll_circle_mixture ht hn z r,
    integral_map (f := fun y => a (Fm y)) (by fun_prop) (ha.comp hFm).aestronglyMeasurable]
  have hi (b : Bool) : Integrable (fun p : Disk × ℂ =>
      a (Fm (z + t • p.1.val + r • turn b p.2))) ((diskBump t n).prod (circleUnif 0 1)) := by
    apply Integrable.of_bound _ C (ae_of_all _ fun p => hC _)
    have hm : Measurable (fun p : Disk × ℂ => z + t • p.1.val + r • turn b p.2) :=
      (by fun_prop : Measurable fun p : Disk × ℂ => z + t • p.1.val).add
        (((turn_continuous b).comp continuous_snd).const_smul r).measurable
    exact ((ha.comp hFm).comp hm).aestronglyMeasurable
  have hor : ∫ p : Disk × ℂ, a (Fm (z + t • p.1.val + r • p.2))
      ∂(diskBump t n).prod (circleUnif 0 1) =
      ∫ p : Disk × ℂ, a (Fm (z + t • p.1.val + r • turn A.orientation p.2))
      ∂(diskBump t n).prod (circleUnif 0 1) := by
    have hi0 : Integrable (fun p : Disk × ℂ => a (Fm (z + t • p.1.val + r • p.2)))
        ((diskBump t n).prod (circleUnif 0 1)) := hi false
    rw [integral_prod _ hi0, integral_prod _ (hi A.orientation)]
    apply integral_congr_ae (ae_of_all _ fun p => ?_)
    exact (turn_integral A.orientation ((ha.comp hFm).comp (by fun_prop))).symm
  rw [hor]
  apply integral_congr_ae
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae ae_unit_circle] with p hp
  rw [show p = (p.1, p.2) from rfl, familyEval_eq A ht.le htδ p.1 hp, hFe]
  exact hK (shifted_circle_tube A.orientation ht.le hr.le p.1 hp)

theorem family_bumps_tendsto {h : Fld U} (hh : ChartGood h)
    (A : AnalyticCircles F z r) (ht : 0 < t) (htδ : t ≤ A.delta) (hr : 0 < r)
    (hF : DifferentiableOn ℂ F (points V)) (hi : InjOn F (points V))
    (hKV : cthickening t (sphere z r) ⊆ points V)
    (hm : MapsTo F (cthickening t (sphere z r)) (points U))
    (hR : GaussianLQG.circleMeasure z r (closedBall 0 R)ᶜ = 0)
    (φ : ℕ → Test V) (ψ : ℕ → Test U)
    (hφ : ∀ᶠ n in atTop, ∀ w, φ n w = bumpMeas n (GaussianLQG.circleMeasure z r) R w)
    (hψs : ∀ᶠ n in atTop, tsupport (ψ n : ℂ → ℝ) ⊆ F '' tsupport (φ n : ℂ → ℝ))
    (hp : ∀ n, ∀ a : ℂ → ℝ, ∫ w, a w * ψ n w = ∫ w, a (F w) * φ n w) :
    ∃ L : ℝ, Tendsto (fun n => h (ψ n)) atTop (𝓝 L) := by
  obtain ⟨i, B, k, l, hg, hbuf⟩ := family_parameters A ht htδ hr hF hi hKV hm
  have hscale : Tendsto (fun n : ℕ => (2 : ℝ)⁻¹ ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  refine ⟨_, chart_family_tendsto hh ht i B k l _ (familyCurve_continuous A ht.le htδ) hg
    _ (familyEval_measurable A ht.le htδ) (fun _ _ => rfl) ψ ?_ ?_⟩
  · filter_upwards [hφ, hψs, hscale.eventually (Iio_mem_nhds ht)] with n hn hs hnt
    apply hs.trans
    rintro _ ⟨w, hw, rfl⟩
    apply buffer_sub_carrier (aa_pos k) (hbuf _ ?_)
    have he : (φ n : ℂ → ℝ) = bumpMeas n (GaussianLQG.circleMeasure z r) R := funext hn
    rw [he] at hw
    exact cthickening_mono hnt.le _ (bumpMeas_support (circleMeasure_sphere hr) hR n hw)
  · filter_upwards [hφ, hscale.eventually (Iio_mem_nhds ht)] with n hn hnt
    intro a ha ⟨C, hC⟩
    exact family_pushed_average A hF hr ht htδ hKV hnt.le hR (φ n) hn (ψ n) (hp n) ha hC

end CriticalFK.P60
