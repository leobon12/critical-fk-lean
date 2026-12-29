import CriticalFK.P91Circle
import CriticalFK.S05DefsGeometry
import Mathlib.Topology.Order.IntermediateValue

/-! U6.birthAttachments, geometry: two deterministic lemmas about the unit circle. A
simple arc of the circle which misses x is an open interval in the turns from x; a point
of the circle around which the boundary of an open set runs along the circle has a
radial collar. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical
namespace CriticalFK.P228
open S04

/-- The turn as a continuous angle, away from the origin of the turns. -/
lemma turn_eq_arg {x z : ℂ} (hx : x ∈ boundaryCircle) (hz : z ∈ boundaryCircle) (hne : z ≠ x) :
    -(z / x) ∈ Complex.slitPlane ∧ turn x z = 1 / 2 + (-(z / x)).arg / (2 * Real.pi) := by
  have hx0 := P91.circle_ne hx
  have hw : ‖z / x‖ = 1 := by
    rw [norm_div, show ‖x‖ = 1 from hx, show ‖z‖ = 1 from hz, div_one]
  set w := z / x
  have hw1 : w ≠ 1 := fun h => hne (by rw [← div_mul_cancel₀ z hx0]; change w * x = x; rw [h, one_mul])
  have hs : -w ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    by_contra h
    simp only [Complex.neg_re, Complex.neg_im, not_or, not_lt, not_not] at h
    have hre : 0 ≤ w.re := by linarith [h.1]
    have him : w.im = 0 := by linarith [h.2]
    have hww : w = (w.re : ℂ) := Complex.ext rfl (by simp [him])
    rw [hww, Complex.norm_real, Real.norm_of_nonneg hre] at hw
    rw [hw] at hww
    exact hw1 (by simpa using hww)
  refine ⟨hs, ?_⟩
  have hpi := Real.pi_pos
  have h1 := Complex.neg_pi_lt_arg (-w)
  have h2 : (-w).arg < Real.pi := lt_of_le_of_ne (Complex.arg_le_pi _) (Complex.slitPlane_arg_ne_pi hs)
  set u := 1 / 2 + (-w).arg / (2 * Real.pi)
  have hu : u ∈ Ico (0 : ℝ) 1 := by
    have e : u = ((-w).arg + Real.pi) / (2 * Real.pi) := by simp only [u]; field_simp; ring
    rw [e]
    exact ⟨div_nonneg (by linarith) (by positivity), (div_lt_one (by positivity)).2 (by linarith)⟩
  have hc : circleFrom x u = z := by
    have e : (2 * Real.pi * u : ℝ) = Real.pi + (-w).arg := by simp only [u]; field_simp
    have h3 : Complex.exp ((-w).arg * Complex.I) = -w := by
      have := Complex.norm_mul_exp_arg_mul_I (-w)
      rwa [norm_neg, hw, Complex.ofReal_one, one_mul] at this
    rw [circleFrom, e, Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I, h3]
    rw [neg_one_mul, neg_neg, mul_div_cancel₀ _ hx0]
  rw [← hc]
  exact P91.turn_circleFrom hx hu

lemma continuousOn_turn {x : ℂ} (hx : x ∈ boundaryCircle) :
    ContinuousOn (turn x) (boundaryCircle \ {x}) := by
  refine ContinuousOn.congr (f := fun z => 1 / 2 + (-(z / x)).arg / (2 * Real.pi)) ?_
    fun z hz => (turn_eq_arg hx hz.1 hz.2).2
  intro z hz
  have h : ContinuousAt (fun z => (-(z / x)).arg) z :=
    ContinuousAt.comp (g := Complex.arg) (Complex.continuousAt_arg (turn_eq_arg hx hz.1 hz.2).1)
      (by fun_prop)
  exact (continuousAt_const.add (h.div_const _)).continuousWithinAt

/-- A simple arc of the circle which misses x is an open interval of turns. -/
theorem arc_interval {x : ℂ} (hx : x ∈ boundaryCircle) {f : ℝ → ℂ} {α β : ℝ} (hαβ : α < β)
    (hf : ContinuousOn f (Icc α β)) (hc : ∀ h ∈ Icc α β, f h ∈ boundaryCircle)
    (hne : ∀ h ∈ Icc α β, f h ≠ x) (hi : InjOn f (Icc α β)) :
    ∃ l r : ℂ, (l = f α ∧ r = f β ∨ l = f β ∧ r = f α) ∧ turn x l < turn x r ∧
      ∀ y ∈ boundaryCircle, (turn x l < turn x y ∧ turn x y < turn x r) ↔
        ∃ h ∈ Ioo α β, y = f h := by
  set φ : ℝ → ℝ := fun h => turn x (f h)
  have hφ : ContinuousOn φ (Icc α β) :=
    (continuousOn_turn hx).comp hf fun h hh => ⟨hc h hh, hne h hh⟩
  have hinj : ∀ y ∈ boundaryCircle, ∀ z ∈ boundaryCircle, turn x y = turn x z → y = z :=
    fun y hy z hz h => by rw [← P91.circleFrom_turn hx hy, h, P91.circleFrom_turn hx hz]
  have hφi : InjOn φ (Icc α β) := fun h hh k hk e => hi hh hk (hinj _ (hc h hh) _ (hc k hk) e)
  have hl := left_mem_Icc.2 hαβ.le
  have hr := right_mem_Icc.2 hαβ.le
  rcases hφ.strictMonoOn_of_injOn_Icc' hαβ.le hφi with hm | hm
  · refine ⟨f α, f β, .inl ⟨rfl, rfl⟩, hm hl hr hαβ, fun y hy => ⟨fun h => ?_, ?_⟩⟩
    · obtain ⟨k, hk, e⟩ := intermediate_value_Ioo hαβ.le hφ ⟨h.1, h.2⟩
      exact ⟨k, hk, (hinj _ (hc k (Ioo_subset_Icc_self hk)) y hy e).symm⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨hm hl (Ioo_subset_Icc_self hk) hk.1, hm (Ioo_subset_Icc_self hk) hr hk.2⟩
  · refine ⟨f β, f α, .inr ⟨rfl, rfl⟩, hm hl hr hαβ, fun y hy => ⟨fun h => ?_, ?_⟩⟩
    · obtain ⟨k, hk, e⟩ := intermediate_value_Ioo' hαβ.le hφ ⟨h.1, h.2⟩
      exact ⟨k, hk, (hinj _ (hc k (Ioo_subset_Icc_self hk)) y hy e).symm⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨hm (Ioo_subset_Icc_self hk) hr hk.2, hm hl (Ioo_subset_Icc_self hk) hk.1⟩

/-- If the boundary curve of an open U in the disk runs along the circle around q, then
the point of label q has a radial collar in U. -/
theorem collar_of_arc {U : Set ℂ} (hU : IsOpen U) (hsub : U ⊆ Metric.ball 0 1) {f : ℝ → ℂ} {l q η : ℝ}
    (hf : ContinuousOn f (Icc 0 l)) (hi : InjOn f (Ico 0 l)) (hper : f 0 = f l)
    (hcl : closure U = U ∪ f '' Icc 0 l) (hq : q ∈ Ioo 0 l) (hη : 0 < η)
    (hc : ∀ q' ∈ Icc 0 l, |q' - q| < η → ‖f q'‖ = 1) : S05.targetCollar U (f q) := by
  have hq1 : ‖f q‖ = 1 := hc q (Ioo_subset_Icc_self hq) (by simpa using hη)
  set K := f '' (Icc 0 l ∩ {q' | η ≤ |q' - q|})
  have hK : IsCompact K := (isCompact_Icc.inter_right (isClosed_le continuous_const (by fun_prop))).image_of_continuousOn
    (hf.mono inter_subset_left)
  have hqK : f q ∉ K := by
    rintro ⟨q', ⟨hq', hd⟩, e⟩
    have hne : q' ≠ q := by rintro rfl; simp at hd; linarith
    rcases eq_or_lt_of_le hq'.2 with h | h
    · have h0 : f 0 = f q := by rw [hper, ← h, e]
      exact hq.1.ne (hi ⟨le_rfl, hq.1.trans hq.2⟩ ⟨hq.1.le, hq.2⟩ h0)
    · exact hne (hi ⟨hq'.1, h⟩ ⟨hq.1.le, hq.2⟩ e)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hK.isClosed.isOpen_compl (f q) hqK
  have hconn : IsPreconnected (Metric.ball (f q) δ ∩ Metric.ball 0 1) :=
    ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
  have hdis : Metric.ball (f q) δ ∩ Metric.ball 0 1 ∩ frontier U = ∅ := by
    ext y
    simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
    rintro ⟨h1, h2⟩ h3
    rw [frontier, hU.interior_eq, hcl] at h3
    rcases h3 with ⟨h | ⟨q', hq', rfl⟩, h4⟩
    · exact h4 h
    · by_cases hd : |q' - q| < η
      · rw [mem_ball_zero_iff, hc q' hq' hd] at h2; exact lt_irrefl _ h2
      · exact hball h1 ⟨q', ⟨hq', not_lt.1 hd⟩, rfl⟩
  have hmeet : (Metric.ball (f q) δ ∩ Metric.ball 0 1 ∩ U).Nonempty := by
    have : f q ∈ closure U := hcl ▸ .inr ⟨q, Ioo_subset_Icc_self hq, rfl⟩
    obtain ⟨y, hy, hyU⟩ := mem_closure_iff.1 this _ Metric.isOpen_ball (Metric.mem_ball_self hδ)
    exact ⟨y, ⟨hy, hsub hyU⟩, hyU⟩
  have hin : Metric.ball (f q) δ ∩ Metric.ball 0 1 ⊆ U := by
    refine hconn.subset_left_of_subset_union hU isClosed_closure.isOpen_compl
      (disjoint_compl_right_iff_subset.2 subset_closure) ?_ hmeet
    intro y hy
    by_cases h1 : y ∈ U
    · exact .inl h1
    · refine .inr fun h2 => ?_
      have : y ∈ Metric.ball (f q) δ ∩ Metric.ball 0 1 ∩ frontier U :=
        ⟨hy, by rw [frontier, hU.interior_eq]; exact ⟨h2, h1⟩⟩
      rw [hdis] at this; exact this
  refine ⟨δ, hδ, fun r hr => hin ⟨?_, ?_⟩⟩
  · have hr0 : 1 - δ < r := (le_max_right _ _).trans_lt hr.1
    rw [Metric.mem_ball, dist_eq_norm]
    have : (r : ℂ) * f q - f q = ((r - 1 : ℝ) : ℂ) * f q := by push_cast; ring
    rw [this, norm_mul, hq1, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith [hr.2])]
    linarith
  · have hr0 : 0 < r := (le_max_left _ _).trans_lt hr.1
    rw [mem_ball_zero_iff, norm_mul, hq1, mul_one, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    exact hr.2

end CriticalFK.P228
