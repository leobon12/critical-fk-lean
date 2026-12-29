import CriticalFK.P104Test
import CriticalFK.P91Labels

/-! P104: automorphisms of the disk keep the orientation of the circle; the canonical chart is an automorphism. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint MoT
open scoped ENNReal
namespace CriticalFK.P104
open S04 P91
open MoT.Sk26 (rootAt)

/-! ### Arcs in the half-plane with the target at infinity -/

theorem cayley_tan {ψ : ℝ} (h : ψ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    S04.cayley ((Real.tan ψ : ℝ) : ℂ) = -Complex.exp ((2 * ψ : ℝ) * Complex.I) := by
  have hc : (Real.cos ψ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.cos_pos_of_mem_Ioo h).ne'
  have h1 : ((Real.tan ψ : ℝ) : ℂ) + Complex.I ≠ 0 := P91.den_ne _
  unfold S04.cayley
  rw [div_eq_iff h1]
  have h2 : ((Real.tan ψ : ℝ) : ℂ) = Real.sin ψ / Real.cos ψ := by rw [Real.tan_eq_sin_div_cos]; push_cast; rfl
  have h3 : Complex.exp ((2 * ψ : ℝ) * Complex.I) = (Real.cos ψ + Real.sin ψ * Complex.I) ^ 2 := by
    rw [Complex.ofReal_cos, Complex.ofReal_sin, ← Complex.exp_mul_I, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have h4 : (Real.sin ψ : ℂ) ^ 2 + (Real.cos ψ : ℂ) ^ 2 = 1 := by exact_mod_cast Real.sin_sq_add_cos_sq ψ
  rw [h2, h3]
  field_simp
  have hI := Complex.I_sq
  linear_combination (Real.sin ψ - Complex.I * Real.cos ψ : ℂ) * h4 * (-1) + (2 * Real.sin ψ * Real.cos ψ ^ 2 + Real.sin ψ ^ 3 +
    Complex.I * Real.cos ψ * Real.sin ψ ^ 2 : ℂ) * hI

theorem root_circleFrom {y : ℂ} (hy : ‖y‖ = 1) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    rootAt y (circleFrom y t) = ((Real.tan (Real.pi * t - Real.pi / 2) : ℝ) : ℂ) := by
  have hψ : Real.pi * t - Real.pi / 2 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by nlinarith [Real.pi_pos, ht.1], by nlinarith [Real.pi_pos, ht.2]⟩
  have h1 : Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I) = S04.cayley ((Real.tan (Real.pi * t - Real.pi / 2) : ℝ) : ℂ) := by
    rw [cayley_tan hψ]
    have : ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I = ((2 * (Real.pi * t - Real.pi / 2) : ℝ) : ℂ) * Complex.I + Real.pi * Complex.I := by
      push_cast; ring
    rw [this, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]
  unfold circleFrom
  rw [rootAt_mul hy, h1, P88.uncayley_cayley (by rw [Complex.ofReal_im])]

theorem turn_pos {y z : ℂ} (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) (h : z ≠ y) : turn y z ∈ Ioo (0 : ℝ) 1 := by
  have h1 := turn_mem y z
  refine ⟨lt_of_le_of_ne h1.1 fun h0 => h ?_, h1.2⟩
  have h2 := circleFrom_turn (x := y) (z := z) hy hz
  rw [← h0, circleFrom_zero] at h2; exact h2.symm

/-- The place on the line, in the chart with `y` at infinity. -/
theorem root_real {y z : ℂ} (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) (h : z ≠ y) :
    rootAt y z = ((Real.tan (Real.pi * turn y z - Real.pi / 2) : ℝ) : ℂ) := by
  have h1 := root_circleFrom hy (turn_pos hy hz h)
  rwa [circleFrom_turn (x := y) (z := z) hy hz] at h1

theorem root_le {y x z : ℂ} (hy : ‖y‖ = 1) (hx : ‖x‖ = 1) (hz : ‖z‖ = 1) (h : x ≠ y) (h' : z ≠ y) :
    turn y x ≤ turn y z ↔ (rootAt y x).re ≤ (rootAt y z).re := by
  have a1 := turn_pos hy hx h
  have a2 := turn_pos hy hz h'
  rw [root_real hy hx h, root_real hy hz h', Complex.ofReal_re, Complex.ofReal_re, Real.strictMonoOn_tan.le_iff_le]
  · constructor
    · intro k; nlinarith [Real.pi_pos]
    · intro k; exact le_of_mul_le_mul_left (by linarith) Real.pi_pos
  · exact ⟨by nlinarith [Real.pi_pos, a1.1], by nlinarith [Real.pi_pos, a1.2]⟩
  · exact ⟨by nlinarith [Real.pi_pos, a2.1], by nlinarith [Real.pi_pos, a2.2]⟩

/-- The arc from `x` to `y`, seen from `y`. -/
theorem arc_seen {x y z : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (h : x ≠ y) (hz : ‖z‖ = 1) (hzy : z ≠ y) :
    turn x z < turn x y ↔ turn y x ≤ turn y z := by
  have a1 := turn_pos hy hx h
  have a2 := turn_pos hy hz hzy
  have b1 := circleFrom_turn (x := y) (z := x) hy hx
  have b2 := circleFrom_turn (x := y) (z := z) hy hz
  have key : ∀ t : ℝ, circleFrom x t = circleFrom y (turn y x + t) := fun t => by
    conv_lhs => rw [← b1]
    unfold circleFrom
    rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
  have per : ∀ t : ℝ, circleFrom y (t + 1) = circleFrom y t := fun t => by
    unfold circleFrom
    have : ((2 * Real.pi * (t + 1) : ℝ) : ℂ) * Complex.I = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I + 2 * Real.pi * Complex.I := by push_cast; ring
    rw [this, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have c1 : turn x y = 1 - turn y x := by
    have : circleFrom x (1 - turn y x) = y := by rw [key, add_sub_cancel, circleFrom_one]
    conv_lhs => rw [← this]
    exact turn_circleFrom hx ⟨by linarith [a1.2], by linarith [a1.1]⟩
  by_cases hle : turn y x ≤ turn y z
  · have : circleFrom x (turn y z - turn y x) = z := by rw [key, add_sub_cancel, b2]
    have c2 : turn x z = turn y z - turn y x := by
      conv_lhs => rw [← this]
      exact turn_circleFrom hx ⟨by linarith, by linarith [a2.2, a1.1]⟩
    rw [c1, c2]; exact ⟨fun _ => hle, fun _ => by linarith [a2.2]⟩
  · push Not at hle
    have : circleFrom x (turn y z - turn y x + 1) = z := by rw [key, show turn y x + (turn y z - turn y x + 1) = turn y z + 1 by ring, per, b2]
    have c2 : turn x z = turn y z - turn y x + 1 := by
      conv_lhs => rw [← this]
      exact turn_circleFrom hx ⟨by linarith [a2.1, a1.2], by linarith⟩
    rw [c1, c2]; exact ⟨fun h => by linarith [a2.1], fun h => absurd h (not_le.2 hle)⟩

/-- The chart rule also on the circle. -/
theorem rootAt_aut' (g : DiskAut) {y : ℂ} (hy : ‖y‖ = 1) :
    ∃ A T : ℝ, 0 < A ∧ ∀ z : ℂ, ‖z‖ = 1 → z ≠ y → rootAt (autMap g y) (autMap g z) = (A : ℂ) * rootAt y z + T := by
  obtain ⟨A, T, hA, H⟩ := rootAt_aut g hy
  refine ⟨A, T, hA, fun z hz hzy => ?_⟩
  have hne : (𝓝[Metric.ball (0 : ℂ) 1] z).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.1 (by rw [closure_ball _ one_ne_zero]; exact mem_closedBall_zero_iff.2 hz.le)
  have hgne : autMap g y - autMap g z ≠ 0 := fun h0 => hzy (by
    have := congrArg (autMap (P88.autI g)) (sub_eq_zero.1 h0)
    rwa [P88.autI_autMap g hy.le, P88.autI_autMap g hz.le, eq_comm] at this)
  have c0 : ContinuousAt (autMap g) z := by
    unfold autMap
    exact (continuousAt_const.mul (continuousAt_id.sub continuousAt_const)).div
      (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)) (P88.one_sub_ne g.2.1 hz.le)
  have c1 : ContinuousAt (fun w => rootAt (autMap g y) (autMap g w)) z := by
    unfold rootAt
    exact (continuousAt_const.mul (continuousAt_const.add c0)).div (continuousAt_const.sub c0) hgne
  have c2 : ContinuousAt (fun w => (A : ℂ) * rootAt y w + T) z := by
    unfold rootAt
    exact (continuousAt_const.mul ((continuousAt_const.mul (continuousAt_const.add continuousAt_id)).div (continuousAt_const.sub continuousAt_id)
      (sub_ne_zero.2 hzy.symm))).add continuousAt_const
  refine tendsto_nhds_unique (c1.tendsto.mono_left (nhdsWithin_le_nhds (s := Metric.ball 0 1))) ((c2.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with w hw using (H w (mem_ball_zero_iff.1 hw)).symm

theorem aut_inj (g : DiskAut) {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) (h : autMap g z = autMap g w) : z = w := by
  have := congrArg (autMap (P88.autI g)) h
  rwa [P88.autI_autMap g hz, P88.autI_autMap g hw] at this

/-- **Automorphisms carry the arc from `x` to `y` to the arc from the image of `x` to the image of `y`.** -/
theorem arc_aut (g : DiskAut) {x y z : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (h : x ≠ y) (hz : ‖z‖ = 1) :
    turn (autMap g x) (autMap g z) < turn (autMap g x) (autMap g y) ↔ turn x z < turn x y := by
  by_cases hzy : z = y
  · rw [hzy]; simp
  have gx := P88.autMap_circle g hx
  have gy := P88.autMap_circle g hy
  have gz := P88.autMap_circle g hz
  have h1 : autMap g x ≠ autMap g y := fun k => h (aut_inj g hx.le hy.le k)
  have h2 : autMap g z ≠ autMap g y := fun k => hzy (aut_inj g hz.le hy.le k)
  obtain ⟨A, T, hA, H⟩ := rootAt_aut' g hy
  rw [arc_seen gx gy h1 gz h2, arc_seen hx hy h hz hzy, root_le gy gx gz h1 h2, root_le hy hx hz h hzy, H x hx h, H z hz hzy]
  simp only [Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re, add_le_add_iff_right]
  exact mul_le_mul_iff_right₀ hA

theorem arc_mass (g : DiskAut) {ν' : Measure ℂ} (hν : ν' boundaryCircleᶜ = 0) {x y : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (h : x ≠ y) :
    (ν'.map (autMap g)) (initialArc (autMap g x) (turn (autMap g x) (autMap g y))) = ν' (initialArc x (turn x y)) := by
  rw [Measure.map_apply (P88.measurable_autMap g) (measurableSet_arc _ _)]
  have h1 : ∀ᵐ z ∂ν', z ∈ boundaryCircle := by rw [ae_iff]; exact hν
  refine measure_congr (Filter.eventuallyEqSet_iff.2 (h1.mono fun z hz => ?_))
  have hz' : ‖z‖ = 1 := hz
  constructor
  · rintro ⟨-, h2⟩; exact ⟨hz, (arc_aut g hx hy h hz').1 h2⟩
  · rintro ⟨-, h2⟩; exact ⟨P88.autMap_circle g hz', (arc_aut g hx hy h hz').2 h2⟩

/-- **The source is a label from the target.** -/
theorem label_back {ν : Measure ℂ} {s a b : ℝ} (hs : 0 < s) (H : CircleLength ν s) {x y : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (h : x ≠ y)
    (h1 : (ν (initialArc x (turn x y))).toReal = a) (hab : a + b = s) : boundaryLabel ν y (b / s) = x := by
  have hfin := CircleLength.finite H
  have e : initialArc x (turn x y) = boundaryCircle \ initialArc y (turn y x) := by
    ext z
    constructor
    · rintro ⟨hz, h2⟩
      have hzy : z ≠ y := fun k => by rw [k] at h2; exact lt_irrefl _ h2
      exact ⟨hz, fun k => not_lt.2 ((arc_seen hx hy h hz hzy).1 h2) k.2⟩
    · rintro ⟨hz, h2⟩
      have h3 : turn y x ≤ turn y z := not_lt.1 fun k => h2 ⟨hz, k⟩
      have hzy : z ≠ y := fun k => by
        have h4 : turn y y = 0 := by
          have := turn_circleFrom (x := y) hy (u := 0) ⟨le_rfl, one_pos⟩
          rwa [circleFrom_zero] at this
        rw [k, h4] at h3; exact absurd (turn_pos hy hx h).1 (not_lt.2 h3)
      exact ⟨hz, (arc_seen hx hy h hz hzy).2 h3⟩
  have h2 : (ν (initialArc y (turn y x))).toReal = b := by
    have h3 := measure_sdiff_add_inter (μ := ν) (s := boundaryCircle) (measurableSet_arc y (turn y x))
    have h4 : boundaryCircle ∩ initialArc y (turn y x) = initialArc y (turn y x) := inter_eq_right.2 fun z hz => hz.1
    rw [← e, h4, circle_mass H] at h3
    have h5 := congrArg ENNReal.toReal h3
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_ofReal hs.le, h1] at h5
    linarith
  have h3 := label_cdf_turn hs H (x := y) hy (z := x) hx
  unfold P91.cdf at h3; rwa [h2] at h3

/-! ### The canonical chart is an automorphism -/

theorem cayley_near {u : ℂ} (h : 0 < u.im) : ‖S04.cayley u - 1‖ ≤ 2 / u.im := by
  have h1 : u + Complex.I ≠ 0 := fun h0 => by
    have := congrArg Complex.im h0; simp only [Complex.add_im, Complex.I_im, Complex.zero_im] at this; linarith
  have h2 : S04.cayley u - 1 = -(2 * Complex.I) / (u + Complex.I) := by unfold S04.cayley; field_simp; ring
  rw [h2, norm_div, norm_neg, norm_mul, Complex.norm_I, mul_one]
  have h3 : u.im ≤ ‖u + Complex.I‖ := by
    have := Complex.im_le_norm (u + Complex.I); simp only [Complex.add_im, Complex.I_im] at this; linarith
  have : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [this]; exact div_le_div_of_nonneg_left zero_le_two h h3

theorem cayley_top {u : ℕ → ℂ} (h : Tendsto (fun n => (u n).im) atTop atTop) : Tendsto (fun n => S04.cayley (u n)) atTop (𝓝 1) := by
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ (h.const_div_atTop 2))
  filter_upwards [h.eventually_gt_atTop 0] with n hn using cayley_near hn

/-- The canonical chart: an automorphism after the fixed map onto the disk. -/
theorem back_aut {y : ℂ} (hy : ‖y‖ = 1) (s b : ℝ) : ∃ g : DiskAut, (∀ w ∈ points hWin, back s b y w = autMap g (S04.cayley w)) ∧ autMap g 1 = y := by
  have e : points dWin = Metric.ball (0 : ℂ) 1 := by ext z; rw [P88.mem_disk, mem_ball_zero_iff]
  have hc := (conf_back hy s b).comp P88.conf_uncayley
  have hb : BijOn (back s b y ∘ uncayley) (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) := by
    rw [← e]
    refine ⟨hc.maps, hc.inj, fun z hz => ?_⟩
    have hz' := P88.mem_disk.1 hz
    have h1 : 0 < (((Real.exp s : ℝ) : ℂ) * rootAt y z + b).im := by
      rw [Complex.add_im, Complex.im_ofReal_mul, Complex.ofReal_im, add_zero]
      exact mul_pos (Real.exp_pos _) (rootAt_pos hy hz')
    refine ⟨S04.cayley (((Real.exp s : ℝ) : ℂ) * rootAt y z + b), P88.conf_cayley.maps h1, ?_⟩
    show back s b y (uncayley (S04.cayley _)) = z
    rw [P88.uncayley_cayley h1.le, back_rootAt hy hz']
  obtain ⟨a, ha, ha0⟩ := hb.surjOn (Metric.mem_ball_self one_pos)
  obtain ⟨l, hl, H⟩ := Lib.N36_3.disk_automorphism (N := back s b y ∘ uncayley) (by rw [ball_eq, ← e]; exact hc.diff) (by rwa [ball_eq])
    (by rwa [ball_eq]) ha0
  let g : DiskAut := ⟨(a, l), mem_ball_zero_iff.1 ha, hl⟩
  have h1 : ∀ w ∈ points hWin, back s b y w = autMap g (S04.cayley w) := fun w hw => by
    have h2 := H (S04.cayley w) (by rw [ball_eq, ← e]; exact P88.conf_cayley.maps hw)
    rw [Function.comp_apply, P88.uncayley_cayley (le_of_lt hw)] at h2
    rw [h2, P88.autMap_def]; unfold Lib.N36_3.diskMob; rw [mul_div_assoc]
  refine ⟨g, h1, ?_⟩
  let u : ℕ → ℂ := fun n => ((n : ℝ) + 1 : ℝ) * Complex.I
  have hu : ∀ n, (u n).im = (n : ℝ) + 1 := fun n => by show (((n : ℝ) + 1 : ℝ) * Complex.I : ℂ).im = _; rw [Complex.im_ofReal_mul, Complex.I_im, mul_one]
  have hut : Tendsto (fun n => (u n).im) atTop atTop := by
    simp only [hu]; exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hv : Tendsto (fun n => (((Real.exp (-s) : ℝ) : ℂ) * (u n - b)).im) atTop atTop := by
    simp only [Complex.im_ofReal_mul, Complex.sub_im, Complex.ofReal_im, sub_zero]
    exact hut.const_mul_atTop (Real.exp_pos _)
  have t1 : Tendsto (fun n => back s b y (u n)) atTop (𝓝 y) := by
    have := (cayley_top hv).const_mul y; rwa [mul_one] at this
  have t2 : Tendsto (fun n => autMap g (S04.cayley (u n))) atTop (𝓝 (autMap g 1)) := by
    have hc : ContinuousAt (autMap g) 1 := by
      unfold autMap
      exact (continuousAt_const.mul (continuousAt_id.sub continuousAt_const)).div
        (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)) (P88.one_sub_ne g.2.1 norm_one.le)
    exact hc.tendsto.comp (cayley_top hut)
  refine tendsto_nhds_unique t2 (t1.congr fun n => h1 _ ?_)
  show 0 < (u n).im; rw [hu]; positivity

end CriticalFK.P104
