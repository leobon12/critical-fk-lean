import CriticalFK.P60FamilyLimit
import Mathlib.Topology.UrysohnsLemma

noncomputable section
open MeasureTheory Set Filter Topology Metric LQGMetric
open scoped ENNReal NNReal Classical Distributions
namespace CriticalFK.P60
open IGBlueprint IGBlueprint.Lib SmallGammaGeodesics.MeasPair

theorem continuous_extension {g : ℂ → ℝ} {U S : Set ℂ}
    (hU : IsOpen U) (hg : ContinuousOn g U) (hS : IsCompact S) (hSU : S ⊆ U) :
    ∃ δ > 0, ∃ G : C(ℂ, ℝ), EqOn G g (thickening δ S) := by
  obtain ⟨δ, hδ, hsub⟩ := hS.exists_cthickening_subset_open hU hSU
  have hcl : IsCompact (closure (thickening δ S)) :=
    hS.cthickening.of_isClosed_subset isClosed_closure (closure_thickening_subset_cthickening δ S)
  have hts : cthickening (δ / 2) S ⊆ thickening δ S :=
    cthickening_subset_thickening' hδ (by linarith) S
  obtain ⟨χ, hχs, hχ1, _⟩ := exists_tsupport_one_of_isOpen_isClosed isOpen_thickening hcl
    isClosed_cthickening hts
  have hχU : tsupport χ ⊆ U := hχs.trans ((thickening_subset_cthickening δ S).trans hsub)
  refine ⟨δ / 2, by linarith, ⟨fun z => χ z * g z, ?_⟩, fun z hz => ?_⟩
  · refine continuous_iff_continuousAt.2 fun z => ?_
    by_cases hz : z ∈ U
    · exact χ.continuous.continuousAt.mul (hg.continuousAt (hU.mem_nhds hz))
    · have h0 : (χ : ℂ → ℝ) =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.1 fun h => hz (hχU h)
      have h1 : (fun _ : ℂ => (0 : ℝ)) =ᶠ[𝓝 z] fun w => χ w * g w :=
        h0.mono fun w hw => by simp only [Pi.zero_apply] at hw; simp [hw]
      exact continuousAt_const.congr h1
  · have : χ z = 1 := hχ1 (thickening_subset_cthickening _ _ hz)
    simp [this]

theorem regular_ofCont (G : C(ℂ, ℝ)) : regular ⊤ (G : ℂ → ℝ) = ofCont G := by
  ext φ
  rw [N25_2.regular_apply (G.continuous.locallyIntegrable.locallyIntegrableOn _),
    ofCont_apply]
  exact integral_congr_ae (ae_of_all _ fun w => mul_comm _ _)

variable {V : Window} {z : ℂ} {r R : ℝ}

theorem circle_test_eventually (hr : 0 < r) (hV : sphere z r ⊆ points V)
    (hR : GaussianLQG.circleMeasure z r (closedBall 0 R)ᶜ = 0) :
    ∀ᶠ n in atTop, planeTest (localTest V (bumpMeas n (GaussianLQG.circleMeasure z r) R)) =
      bumpMeas n (GaussianLQG.circleMeasure z r) R := by
  obtain ⟨δ, hδ, hd⟩ := (isCompact_sphere z r).exists_cthickening_subset_open V.isOpen hV
  have hs : Tendsto (fun n : ℕ => (2 : ℝ)⁻¹ ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  filter_upwards [hs.eventually (Iio_mem_nhds hδ)] with n hn
  exact localTest_eq ((bumpMeas_support (circleMeasure_sphere hr) hR n).trans
    ((cthickening_mono hn.le _).trans hd))

theorem regular_bumps_tendsto {b : ℂ → ℝ} (hb : ContinuousOn b (points V))
    (hr : 0 < r) (hV : sphere z r ⊆ points V)
    (hR : GaussianLQG.circleMeasure z r (closedBall 0 R)ᶜ = 0)
    (φ : ℕ → Test V)
    (hφ : ∀ᶠ n in atTop, ∀ w, φ n w = bumpMeas n (GaussianLQG.circleMeasure z r) R w) :
    ∃ L : ℝ, Tendsto (fun n => ∫ w, b w * φ n w) atTop (𝓝 L) := by
  obtain ⟨δ, hδ, G, hG⟩ := continuous_extension
    V.isOpen hb (isCompact_sphere z r) hV
  have hs : Tendsto (fun n : ℕ => (2 : ℝ)⁻¹ ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  refine ⟨_, (CircleAvg.tendsto_mollAvg_ofCont G r z).congr' ?_⟩
  filter_upwards [hφ, hs.eventually (Iio_mem_nhds hδ)] with n hn hnd
  have hp : ∫ w, b w * φ n w = ∫ w, G w * bumpMeas n (GaussianLQG.circleMeasure z r) R w := by
    apply integral_congr_ae (ae_of_all _ fun w => ?_)
    rw [hn]
    by_cases hw : w ∈ tsupport (bumpMeas n (GaussianLQG.circleMeasure z r) R : ℂ → ℝ)
    · rw [hG (cthickening_subset_thickening' hδ hnd _
        (bumpMeas_support (circleMeasure_sphere hr) hR n hw))]
    · rw [image_eq_zero_of_notMem_tsupport hw, mul_zero, mul_zero]
  rw [hp, ← N25_2.regular_apply (G.continuous.locallyIntegrable.locallyIntegrableOn _),
    pairing_bumpMeas n hR, regular_ofCont]
  exact (GaussianLQG.integral_circleMeasure z r
    (((map_continuous (ofCont G)).comp
      (continuous_bumpTest n)).aestronglyMeasurable)).symm

end CriticalFK.P60
