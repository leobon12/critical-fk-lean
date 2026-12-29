import CriticalFK.P155Local
import IGBlueprint.Lib.KoebeScaling
import IGBlueprint.Lib.N8_2ArcFarChart
import CriticalFK.P126Joint

/-! P155, part 15: a conformal map sends a small ball around `q` into a small ball with rational data, and a ball twice as
big lies in the image. The radius upstairs depends on the distance of `q` to the boundary only. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped NNReal ENNReal Real
namespace CriticalFK.P155
open CriticalFK.P126

theorem small_const : ∃ t : ℝ, 0 < t ∧ t ≤ 1 / 2 ∧ ∀ {f : ℂ → ℂ} {a : ℂ} {r : ℝ}, 0 < r → DifferentiableOn ℂ f (Metric.ball a r) →
    InjOn f (Metric.ball a r) → ∀ w ∈ Metric.ball a (t * r), ‖f w - f a‖ ≤ r * ‖deriv f a‖ / 50 := by
  set C : ℝ := 2 * QuantumZipper.CA.Koebe.koebeGrowthConst + 2 with hC
  have hC0 : 0 < C := by have := QuantumZipper.CA.Koebe.koebeGrowthConst_pos; positivity
  refine ⟨1 / (100 * (1 + C)), by positivity, ?_, fun {f a r} hr hd hi w hw => ?_⟩
  · rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  set t : ℝ := 1 / (100 * (1 + C)) with ht
  have ht0 : 0 < t := by positivity
  have ht1 : t * (1 + C) = 1 / 100 := by rw [ht]; field_simp
  have ht2 : t ≤ 1 / 100 := by nlinarith
  let e : ℂ → ℂ := fun z => a + z
  have hm : MapsTo e (Metric.ball 0 r) (Metric.ball a r) := fun z hz => by
    rw [mem_ball_iff_norm]; simpa [e] using mem_ball_zero_iff.1 hz
  have hde : Differentiable ℂ e := by fun_prop
  have hg : DifferentiableOn ℂ (fun z => f (e z) - f a) (Metric.ball 0 r) := (hd.comp hde.differentiableOn hm).sub_const _
  have hgi : InjOn (fun z => f (e z) - f a) (Metric.ball 0 r) := fun x hx y hy hxy => by
    have := hi (hm hx) (hm hy) (sub_left_injective hxy)
    exact add_left_cancel this
  have hw' : ‖w - a‖ < t * r := mem_ball_iff_norm.1 hw
  have h1 := IGBlueprint.Lib.N8_2Arc.koebe_near hr hg hgi (by simp [e]) (w := w - a) (by nlinarith)
  have hder : deriv (fun z => f (e z) - f a) 0 = deriv f a := by
    rw [deriv_sub_const]
    have := deriv_comp_const_add f a 0
    simpa [e] using this
  have he : e (w - a) = w := by simp [e]
  simp only [hder, he] at h1
  rw [← hC] at h1
  have h2 : ‖f w - f a‖ ≤ C * ‖deriv f a‖ * ‖w - a‖ ^ 2 / r + ‖deriv f a‖ * ‖w - a‖ := by
    calc ‖f w - f a‖ = ‖(f w - f a - deriv f a * (w - a)) + deriv f a * (w - a)‖ := by rw [sub_add_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add h1 (norm_mul _ _).le)
  have h3 : ‖w - a‖ ^ 2 / r ≤ t * r := by
    rw [div_le_iff₀ hr]
    have := norm_nonneg (w - a)
    nlinarith [mul_pos ht0 hr]
  have h4 := norm_nonneg (deriv f a)
  have h5 : C * ‖deriv f a‖ * ‖w - a‖ ^ 2 / r ≤ C * ‖deriv f a‖ * (t * r) := by
    rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left h3 (by positivity)
  have h6 : ‖deriv f a‖ * ‖w - a‖ ≤ ‖deriv f a‖ * (t * r) := mul_le_mul_of_nonneg_left hw'.le h4
  have h7 : C * ‖deriv f a‖ * (t * r) + ‖deriv f a‖ * (t * r) = r * ‖deriv f a‖ * (t * (1 + C)) := by ring
  rw [ht1] at h7
  have : 0 ≤ r * ‖deriv f a‖ := by positivity
  linarith

/-- The closed ball of the picked data lies in the image. -/
theorem ball_in_image {D S : Window} {F : ℂ → ℂ} (hF : Conf F D S) {q : ℂ} {δ : ℝ} (hδ : 0 < δ) (hq : Metric.ball q δ ⊆ points D) {c : ℂ} {ρ : ℝ}
    (h : dist c (F q) + ρ < δ * ‖deriv F q‖ / 4) : Metric.closedBall c ρ ⊆ F '' points D := fun z hz => by
  have h1 := IGBlueprint.Lib.KoebeScaling.ball_subset_image_quarter_disk hδ (hF.diff.mono hq) (hF.inj.mono hq)
  refine image_mono hq (h1 (Metric.mem_ball.2 ?_))
  linarith [dist_triangle z c (F q), Metric.mem_closedBall.1 hz]

/-- The pick of rational data. -/
theorem pick {t : ℝ} (ht : ∀ {f : ℂ → ℂ} {a : ℂ} {r : ℝ}, 0 < r → DifferentiableOn ℂ f (Metric.ball a r) →
      InjOn f (Metric.ball a r) → ∀ w ∈ Metric.ball a (t * r), ‖f w - f a‖ ≤ r * ‖deriv f a‖ / 50)
    {D S : Window} {F : ℂ → ℂ} (hF : Conf F D S) {q : ℂ} {δ : ℝ} (hδ : 0 < δ) (hq : Metric.ball q δ ⊆ points D) :
    ∃ (i : ℕ) (l : ℚ), 0 < (l : ℝ) ∧ dist (den i) (F q) + l < δ * ‖deriv F q‖ / 4 ∧
      MapsTo F (Metric.ball q (t * δ)) (Metric.ball (den i) ((l : ℝ) / 2)) := by
  have hR : 0 < δ * ‖deriv F q‖ := mul_pos hδ (norm_pos_iff.2 (hF.deriv_ne (hq (Metric.mem_ball_self hδ))))
  set R := δ * ‖deriv F q‖ with hRd
  obtain ⟨i, hi⟩ := (TopologicalSpace.denseRange_denseSeq ℂ).exists_mem_open Metric.isOpen_ball ⟨F q, Metric.mem_ball_self (show 0 < R / 100 by positivity)⟩
  have hi' : dist (den i) (F q) < R / 100 := hi
  obtain ⟨l, hl1, hl2⟩ := exists_rat_btwn (show R / 10 < R / 5 by linarith)
  refine ⟨i, l, by linarith, by linarith, fun w hw => ?_⟩
  have h1 := ht hδ (hF.diff.mono hq) (hF.inj.mono hq) w hw
  rw [← dist_eq_norm] at h1
  rw [Metric.mem_ball]
  have := dist_triangle_right (F w) (den i) (F q)
  linarith

end CriticalFK.P155
