import CriticalFK.P431Coupling
import IGBlueprint.Lib.N14_2Adjacent

/-! P431: a trunk at `κ = 4` has contacts with both rays near 0 and near ∞ (the proof of `MoT.S12G.ae_near`, `ae_far` with the reversal at 4). -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P431
attribute [-instance] IGBlueprint.curveTopology

theorem force_side (s : Side) : s.select (-1 : ℝ) (-1) < avoid 4 := by cases s <;> norm_num [avoid, Side.select]

theorem ae_near (s : Side) : ∀ᵐ c ∂chordal 4 trunk, ∀ ε : ℝ, 0 < ε → ∃ x ∈ s.ray, |x| < ε ∧ realPt x ∈ c.trace := by
  have h := N6_2Germ.n6_2_full 4 trunk s ord4 trunk_ready (by
    rw [N3_2.cum_adjacent_side _ _ _ le_rfl]; exact force_side s)
  filter_upwards [h, ae_good trunk_legal] with c hc hg δ hδ
  have hcont : ContinuousAt c.run 0 := (N17_2Window.continuous_run c).continuousAt
  have hnb : pt '' Metric.ball (0 : ℂ) δ ∈ 𝓝 (c.run 0) := by
    rw [show c.run 0 = pt 0 from hg.2.2.1]
    exact (OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball).mem_nhds ⟨0, Metric.mem_ball_self hδ, rfl⟩
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 (hcont hnb)
  obtain ⟨t, ht, x, hx, e⟩ := hc ε hε
  obtain ⟨z, hz, hze⟩ := hb (show t ∈ Metric.ball (0 : ℝ) ε by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1]
    exact ht.2.trans_le (min_le_right _ _))
  have hzx : z = (x : ℂ) := OnePoint.coe_injective (hze.trans e.symm)
  rw [hzx, mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs] at hz
  exact ⟨x, hx, hz, e ▸ N9_8.run_mem_trace c t⟩

theorem ae_far (s : Side) : ∀ᵐ c ∂chordal 4 trunk, ∀ R : ℝ, ∃ x ∈ s.ray, R < |x| ∧ realPt x ∈ c.trace := by
  have hrev := (N14_2.ordinary_adjacent ord4 (-1) (-1) (by norm_num) (by norm_num)).2.2
  have hcont : Continuous antiExchange := N3_2.continuous_mirror.comp N17_2Rev.continuous_exchange
  have hme : Measurable fun c : Curve => c.map antiExchange := N61_1.measurable_cmap hcont
  have hmr : Measurable Curve.rev :=
    N17_2Rev.continuous_rev.measurable
  suffices h : ∀ n : ℕ, ∀ᵐ c ∂chordal 4 trunk, ¬ Disjoint c.realTrace (s.ray ∩ {x | (n : ℝ) < |x|}) by
    filter_upwards [ae_all_iff.2 h] with c hc R
    obtain ⟨n, hn⟩ := exists_nat_ge R
    obtain ⟨x, hx, hxs, hxn⟩ := not_disjoint_iff.1 (hc n)
    exact ⟨x, hxs, hn.trans_lt hxn, hx⟩
  intro n
  have hO : IsOpen (s.ray ∩ {x : ℝ | (n : ℝ) < |x|}) := (N3_2.ray_open s).inter (isOpen_lt continuous_const continuous_abs)
  have hN : MeasurableSet {c : Curve | Disjoint c.realTrace (s.ray ∩ {x | (n : ℝ) < |x|})} := N5_1.measurableSet_disjoint hO
  show ∀ᵐ c ∂adjLaw 4 (-1) (-1), _
  rw [← hrev]
  refine (ae_map_iff hme.aemeasurable hN.compl).2 ?_
  refine (ae_map_iff hmr.aemeasurable (hme hN.compl)).2 ?_
  filter_upwards [ae_near s] with c hc
  obtain ⟨x, hx, hxn, hxt⟩ := hc (1 / ((n : ℝ) + 1)) (by positivity)
  have hx0 : x ≠ 0 := by
    rintro rfl
    have : 0 < s.sign * 0 := hx
    simp at this
  have hxp : 0 < |x| := abs_pos.2 hx0
  refine not_disjoint_iff.2 ⟨x⁻¹, ?_, ?_, ?_⟩
  · show realPt x⁻¹ ∈ (c.rev.map antiExchange).trace
    rw [N6_3Fin.map_trace_of hcont, N14_1.trace_rev_eq]
    exact ⟨_, hxt, S12G.antiExchange_real hx0⟩
  · show 0 < s.sign * x⁻¹
    have h1 : 0 < s.sign * x := hx
    have : s.sign * x⁻¹ = (s.sign * x) * (x⁻¹ * x⁻¹) := by field_simp
    rw [this]
    exact mul_pos h1 (mul_self_pos.2 (inv_ne_zero hx0))
  · show (n : ℝ) < |x⁻¹|
    rw [abs_inv]
    have h1 : |x| * ((n : ℝ) + 1) < 1 := (lt_div_iff₀ (by positivity)).1 hxn
    have h2 : |x|⁻¹ * |x| = 1 := inv_mul_cancel₀ hxp.ne'
    nlinarith

end CriticalFK.P431
