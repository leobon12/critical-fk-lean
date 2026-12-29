import CriticalFK.P206SleeveVariance
import CriticalFK.P206SleeveModes
import CriticalFK.P205Chart

/-! P206: a countable family of Gaussian boundary readings in rotated charts. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric IGBlueprint
open scoped Real ENNReal ContDiff
namespace CriticalFK.P206
open S10 P205 IGBlueprint.Lib.N79_1Cmn IGBlueprint.QMarkov

theorem chart_rotate {W : Window} {d : ℂ → ℂ} (hc : Chart W d) (θ : ℝ) :
    Chart W (fun z => cis θ * d z) := by
  refine ⟨hc.adm, hc.diff.const_mul _, ?_, ?_, ?_⟩
  · intro z hz w hw he
    exact hc.inj hz hw (mul_left_cancel₀ (by simp [cis]) he)
  · intro z hz
    rw [mem_ball_zero_iff, norm_cis_mul]
    exact mem_ball_zero_iff.1 (hc.maps hz)
  · obtain ⟨r, h0, h1, hr⟩ := hc.ring
    refine ⟨r, h0, h1, fun z hz => ?_⟩
    obtain ⟨w, hw, he⟩ := hr (show r < ‖cis (-θ) * z‖ ∧ ‖cis (-θ) * z‖ < 1 by
      simpa only [norm_cis_mul] using (show r < ‖z‖ ∧ ‖z‖ < 1 from hz))
    refine ⟨w, hw, ?_⟩
    change cis θ * d w = z
    rw [he]
    simpa only [neg_neg] using cis_neg_mul (-θ) z

theorem pull_rotate {W : Window} {d : ℂ → ℂ}
    (hd : DifferentiableOn ℂ d (points W)) (θ : ℝ) (ψ : ℂ → ℝ) :
    pull W (fun z => cis θ * d z) ψ = pull W d (fun z => ψ (cis θ * z)) := by
  funext z
  unfold pull
  by_cases hz : z ∈ points W
  · simp only [indicator_of_mem hz]
    rw [deriv_const_mul (cis θ) (hd.differentiableAt (W.isOpen.mem_nhds hz)),
      norm_cis_mul]
  · simp only [indicator_of_notMem hz]

/-- Every mode and both rotations hold on one event of full measure. -/
theorem gaussian_mode_sleeve_traces {W : Window} {d : ℂ → ℂ} (hc : Chart W d)
    {c : ℂ → ℝ} (hcl : LocallyIntegrableOn c (points W)) :
    ∀ᵐ h ∂gffLaw W c, ∀ n : ℕ, ∀ b : Bool, ∀ flip : Bool,
      let θ : ℝ := if flip then Real.pi else 0
      let σ : ℂ := if flip then -1 else 1
      Tendsto (fun k =>
        h (asTest W (pull W d (fun z => sleeveDensity k (modeTest n b σ)
          (cis (-θ) * z)))) -
        ∫ z, c z * pull W d (fun z => sleeveDensity k (modeTest n b σ)
          (cis (-θ) * z)) z) atTop (𝓝 0) := by
  refine ae_all_iff.2 fun n => ae_all_iff.2 fun b => ae_all_iff.2 fun flip => ?_
  dsimp only
  have h := gaussian_sleeve_trace (chart_rotate hc (-(if flip then Real.pi else 0)))
    hcl (modeTest_test n b (if flip then -1 else 1))
  simpa only [pull_rotate hc.diff] using h

/-- A sphere chart restricted to a domain containing a full boundary collar
is a chart of the precise type used by the Gaussian variance estimate. -/
theorem chart_of_collar {f : SphereMap} {V : Region} {W : Window}
    (hf : Extended f disc V) (hW : LQGMetric.ZBAdmissible W)
    (hWV : points W ⊆ flat V) {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1)
    (hin : ∀ z, r < ‖z‖ → ‖z‖ < 1 → z ∈ finDisc f ∧ localCoord f z ∈ points W) :
    Chart W (coord f) := by
  refine ⟨hW, (coord_diff hf).mono hWV, (coord_inj hf).mono hWV, ?_, ?_⟩
  · intro z hz
    exact mem_ball_zero_iff.2 (coord_spec hf (hWV hz)).1
  · refine ⟨(r + 1) / 2, by linarith, by linarith, fun z hz => ?_⟩
    have h := hin z (by linarith [hz.1]) hz.2
    exact ⟨localCoord f z, h.2, coord_local hf h.1⟩

end CriticalFK.P206
