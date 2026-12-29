import CriticalFK.P05CeilingAE
import CriticalFK.P05ContinuousMeasurable
import LQGMetric.Field.ExistGFF

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open LQGMetric DFGPS SupTail
namespace CriticalFK.P05

lemma compact_subset_square {K : Set ℂ} (hK : IsCompact K) :
    ∃ a : ℂ, ∃ R : ℝ, 0 < R ∧ K ⊆ ferniqueBox a R := by
  obtain ⟨R, hR, hKR⟩ := hK.isBounded.subset_closedBall_lt 0 (0 : ℂ)
  refine ⟨⟨-R, -R⟩, 2 * R, by positivity, ?_⟩
  intro x hx
  have hn : ‖x‖ ≤ R := by simpa using hKR hx
  have hr := abs_le.1 (x.abs_re_le_norm.trans hn)
  have hi := abs_le.1 (x.abs_im_le_norm.trans hn)
  change (-R ≤ x.re ∧ x.re ≤ -R + 2 * R) ∧ (-R ≤ x.im ∧ x.im ≤ -R + 2 * R)
  constructor <;> constructor <;> linarith

/-- The exact critical coefficient two, uniformly over every sufficiently small radius. -/
theorem whole_plane_compact_ceiling {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {h : Ω → DistC} {H : ℝ → ℂ → Ω → ℝ}
    (hh : IsWholePlaneGFF h P) (hH : IsCircleAvgVersion h P H)
    (hm : ∀ r, 0 < r → ∀ z, Measurable (H r z))
    {K : Set ℂ} (hK : IsCompact K) :
    ∀ᵐ ω ∂P, ∃ C : ℝ, ∀ x ∈ K, ∀ ε ∈ Ioo (0 : ℝ) 1,
      H ε x ω - 2 * Real.log (1 / ε) ≤ C := by
  obtain ⟨a, R, hR, hKR⟩ := compact_subset_square hK
  filter_upwards [whole_plane_square_ceiling hh hH hm a hR] with ω hω
  obtain ⟨b, hb⟩ := hω
  refine ⟨b, fun x hx ε hε => ?_⟩
  have ht : 0 ≤ -Real.log ε := neg_nonneg.2 (Real.log_nonpos hε.1.le hε.2.le)
  have hu := hb (-Real.log ε) ht x (hKR hx)
  rw [neg_neg, Real.exp_log hε.1] at hu
  rw [one_div, Real.log_inv]
  linarith

lemma whole_plane_increment_ceiling {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {h : Ω → DistC} {H : ℝ → ℂ → Ω → ℝ}
    (hh : IsWholePlaneGFF h P) (hH : IsCircleAvgVersion h P H)
    (hm : ∀ r, 0 < r → ∀ z, Measurable (H r z))
    {K : Set ℂ} (hK : IsCompact K) {R : ℝ} (hR : 0 < R) :
    ∀ᵐ ω ∂P, ∃ C : ℝ, ∀ x ∈ K, ∀ ε ∈ Ioo (0 : ℝ) 1,
      (H ε x ω - H R x ω) - 2 * Real.log (1 / ε) ≤ C := by
  filter_upwards [whole_plane_compact_ceiling hh hH hm hK] with ω hω
  obtain ⟨C, hC⟩ := hω
  have hc : Continuous (fun x => |H R x ω|) :=
    ((hH.cont ω).comp_continuous
      (by fun_prop : Continuous (fun x : ℂ => (R, x)))
      (fun _ => ⟨hR, mem_univ _⟩)).abs
  obtain ⟨B, hB⟩ := (hK.image hc).bddAbove
  refine ⟨C + B, fun x hx ε hε => ?_⟩
  have hb := abs_le.1 (hB (mem_image_of_mem _ hx))
  have := hC x hx ε hε
  linarith

end CriticalFK.P05
