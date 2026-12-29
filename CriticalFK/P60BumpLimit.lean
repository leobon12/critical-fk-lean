import CriticalFK.P60BumpLaw
import IGBlueprint.Lib.N76_1FinRead

noncomputable section
open MeasureTheory Set Filter Topology Metric QuantumZipper
open scoped ENNReal NNReal Classical

namespace CriticalFK.P60
open IGBlueprint IGBlueprint.Lib
open N76_1Fin N76_1CircleIndex N76_1ZeroWidth N76_1ChartIndex N76_1TargetSmooth

abbrev Disk := ↥(closedBall (0 : ℂ) 1)

def diskZero : Disk := ⟨0, by simp⟩

theorem diskBump_tendsto {t : ℝ} (ht : 0 < t) {f : Disk → ℝ} (hf : Continuous f) :
    Tendsto (fun n => ∫ a, f a ∂diskBump t n) atTop (𝓝 (f diskZero)) := by
  have hscale : Tendsto (fun n : ℕ => (2 : ℝ)⁻¹ ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  apply Metric.tendsto_nhds.2
  intro ε hε
  obtain ⟨δ, hδ, hu⟩ := Metric.continuous_iff.1 hf diskZero (ε / 2) (half_pos hε)
  filter_upwards [hscale.eventually (Iio_mem_nhds (lt_min ht (mul_pos ht hδ)))] with n hn
  have hnt : (2 : ℝ)⁻¹ ^ n ≤ t := (hn.trans_le (min_le_left _ _)).le
  haveI := diskBump_probability ht hnt
  rw [Real.dist_eq]
  refine (avg_close hf.aestronglyMeasurable (ε := ε / 2) ?_).trans_lt (half_lt_self hε)
  filter_upwards [ae_diskBump_norm ht hnt] with a ha
  apply (hu a ?_).le
  rw [Subtype.dist_eq, show (diskZero : ℂ) = 0 from rfl, dist_zero_right]
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht] at ha
  exact (mul_lt_mul_iff_right₀ ht).1 (ha.trans_lt (hn.trans_le (min_le_right _ _)))

/-- A family of curve readings remains valid when the centres are averaged by
LQG's dyadic bump law. -/
theorem chart_family_tendsto {U : Window} {h : Fld U} (hh : ChartGood h)
    {t : ℝ} (ht : 0 < t) (i B k l : ℕ) (c : Disk → CurveIndex) (hc : Continuous c)
    (hg : ∀ a s, 0 < s → s ≤ aa k →
      (c a, s) ∈ good U (rr i) ((B : ℝ) + 1) (aa k) (mm l) 0)
    (e : Disk × ℂ → ℂ) (he : Measurable e)
    (hec : ∀ a v, e (a, v) = circleEval (c a, 0) v)
    (ψ : ℕ → Test U)
    (hs : ∀ᶠ n in atTop, tsupport (ψ n : ℂ → ℝ) ⊆
      (carrier U ((B : ℝ) + 1) (aa k) : Set ℂ))
    (hp : ∀ᶠ n in atTop, ∀ f : ℂ → ℝ, Measurable f → (∃ C, ∀ w, ‖f w‖ ≤ C) →
      ∫ w, f w * ψ n w = ∫ p, f (e p) ∂(diskBump t n).prod (circleUnif 0 1)) :
    Tendsto (fun n => h (ψ n)) atTop (𝓝 (rawRead h (c diskZero))) := by
  obtain ⟨M, -, hM⟩ := class_control hh i B k l
  have hf : Continuous (fun a => rawRead h (c a)) := by
    refine Metric.continuous_iff.2 fun a ε hε => ?_
    obtain ⟨δ, hδ, hd⟩ := (hM 0).1 ε hε
    obtain ⟨η, hη, hηc⟩ := Metric.continuous_iff.1 hc a δ hδ
    exact ⟨η, hη, fun a' ha' => hd _ (hg a' _ (aa_pos k) le_rfl)
      _ (hg a _ (aa_pos k) le_rfl) (hηc a' ha')⟩
  apply (diskBump_tendsto ht hf).congr'
  have hscale : Tendsto (fun n : ℕ => (2 : ℝ)⁻¹ ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  filter_upwards [hs, hp, hscale.eventually (Iio_mem_nhds ht)] with n hn hpn hnt
  haveI := diskBump_probability ht hnt.le
  exact (chart_average hh (diskBump t n) i B k l c hc hg e he hec (ψ n) hn hpn).symm

end CriticalFK.P60
