import CriticalFK.P356Cov
import CriticalFK.P356Hilbert
import MoT.S03A2E

/-! U8.6a: assembly. The zoomed pairings are almost sure limits of neutral pairings of the
whole-plane field with small supports. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open LQGMetric (TestC TestC0 logCov testAffinePull)
open scoped ENNReal NNReal Classical
namespace CriticalFK.P356

/-- The rescaled test. -/
def push (η : ℝ) (x : ℂ) (φ : Test S16.unitWindow) : TestC :=
  (η ^ 2)⁻¹ • testAffinePull η x (asTest ⊤ φ)

theorem push_apply {η : ℝ} (hη : 0 < η) (x : ℂ) (φ : Test S16.unitWindow) (z : ℂ) :
    push η x φ z = (η ^ 2)⁻¹ * φ ((z - x) / η) := by
  show (η ^ 2)⁻¹ * testAffinePull η x (asTest ⊤ φ) z = _
  rw [LQGMetric.testAffinePull_apply _ _ hη.ne', MoT.S03F1.asTest_apply le_top]

theorem integral_push {η : ℝ} (hη : 0 < η) (x : ℂ) (φ : Test S16.unitWindow) :
    ∫ z, push η x φ z = ∫ z, φ z := by
  have h1 := LQGMetric.GFFInv.integral_comp_aff (fun z => φ z) hη x
  simp_rw [push_apply hη]
  rw [integral_const_mul, h1]
  field_simp

theorem integral_abs_push {η : ℝ} (hη : 0 < η) (x : ℂ) (φ : Test S16.unitWindow) :
    ∫ z, |push η x φ z| = ∫ z, |φ z| := by
  have h1 := LQGMetric.GFFInv.integral_comp_aff (fun z => |φ z|) hη x
  simp_rw [push_apply hη, abs_mul, abs_of_pos (show 0 < (η ^ 2)⁻¹ by positivity)]
  rw [integral_const_mul, h1]
  field_simp

theorem zoom_eval {η : ℝ} (hη : 0 < η) (x : ℂ) (h : PlaneField) (φ : Test S16.unitWindow) :
    S16.zoomReader h η x φ = h (push η x φ) - quantumCircle h x η * ∫ z, φ z := by
  rw [zoomReader_eq hη, MoT.S03F1.restrict_eval le_top, big, MoT.S03F1.shift_eval,
    LQGMetric.GFFInv.affineComp_apply, push, map_smul, smul_eq_mul]
  simp only [MoT.S03F1.asTest_apply le_top]
  ring

/-- The neutral approximation. -/
def approx (η : ℝ) (x : ℂ) (φ : Test S16.unitWindow) (n : ℕ) : TestC :=
  push η x φ - (∫ z, φ z) • circleTest (U := ⊤) x η n

theorem approx_apply (η : ℝ) (x : ℂ) (φ : Test S16.unitWindow) (n : ℕ) (z : ℂ) :
    approx η x φ n z = push η x φ z - (∫ z, φ z) * circleTest (U := ⊤) x η n z := rfl

def size (φ : Test S16.unitWindow) : ℝ := (∫ z, |φ z|) + |∫ z, φ z|

theorem size_nonneg (φ : Test S16.unitWindow) : 0 ≤ size φ :=
  add_nonneg (integral_nonneg fun _ => abs_nonneg _) (abs_nonneg _)

theorem test_int {U : Window} (r : Test U) : Integrable (fun z => r z) :=
  r.continuous.integrable_of_hasCompactSupport r.hasCompactSupport

theorem approx_facts {η : ℝ} (hη : 0 < η) (x : ℂ) (φ : Test S16.unitWindow) :
    ∀ᶠ n in atTop, ∫ z, approx η x φ n z = 0 ∧ (∫ z, |approx η x φ n z| ≤ size φ) ∧
      ∀ z, 2 * η < dist z x → approx η x φ n z = 0 := by
  have hlim : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  filter_upwards [hlim.eventually (Iio_mem_nhds hη)] with n hn
  obtain ⟨c0, c1, c2⟩ := MoT.S03A2.test_facts (U := ⊤) (z := x) (n := n) hη (subset_univ _)
  have i1 := test_int (push η x φ)
  have i2 := test_int (circleTest (U := ⊤) x η n)
  simp only [approx_apply]
  refine ⟨?_, ?_, fun z hz => ?_⟩
  · rw [integral_sub i1 (i2.const_mul _), integral_const_mul, c1, integral_push hη]; ring
  · calc _ ≤ ∫ z, (|push η x φ z| + |∫ z, φ z| * circleTest (U := ⊤) x η n z) := by
          refine integral_mono (i1.sub (i2.const_mul _)).abs (i1.abs.add (i2.const_mul _))
            fun z => ?_
          refine (abs_sub _ _).trans ?_
          rw [abs_mul, abs_of_nonneg (c0 z)]
      _ = size φ := by
          rw [integral_add i1.abs (i2.const_mul _), integral_const_mul, c1, mul_one,
            integral_abs_push hη, size]
  · have h1 : circleTest (U := ⊤) x η n z = 0 := image_eq_zero_of_notMem_tsupport fun h => by
      have h2 : dist z x ≤ η + ((n : ℝ) + 1)⁻¹ := c2 h
      have h3 : ((n : ℝ) + 1)⁻¹ < η := hn
      linarith
    have h2 : φ ((z - x) / η) = 0 := MoT.S03F1.test_off φ fun h => by
      rw [points_unit, mem_ball_zero_iff, norm_div, Complex.norm_real,
        Real.norm_of_nonneg hη.le, div_lt_one hη, ← dist_eq_norm] at h
      linarith
    rw [h1, push_apply hη, h2]; ring

theorem approx_tendsto {η : ℝ} (hη : 0 < η) (x : ℂ) (φ : Test S16.unitWindow) :
    ∀ᵐ h ∂S01.wholePlaneLaw,
      Tendsto (fun n => h (approx η x φ n)) atTop (𝓝 (S16.zoomReader h η x φ)) := by
  filter_upwards [P40.plane_raw] with h hh
  have h1 := hh x η ⟨hη, subset_univ _⟩
  rw [zoom_eval hη]
  have h2 := (tendsto_const_nhds (x := h (push η x φ))).sub (h1.mul_const (∫ z, φ z))
  refine h2.congr fun n => ?_
  rw [approx, map_sub, map_smul, smul_eq_mul, mul_comm]

/-- **The waves of two separated zooms almost factorize.** -/
theorem zoom_waves {x y : ℂ} (hxy : x ≠ y) {η : ℝ} (hη : 0 < η) (h8 : 8 * η ≤ dist x y)
    (φ ψ : Test S16.unitWindow) (a b : ℝ) :
    |∫ h, wave φ a (S16.zoomReader h η x) * wave ψ b (S16.zoomReader h η y) ∂S01.wholePlaneLaw -
      (∫ h, wave φ a (S16.zoomReader h η x) ∂S01.wholePlaneLaw) *
        ∫ h, wave ψ b (S16.zoomReader h η y) ∂S01.wholePlaneLaw| ≤
      Real.exp (8 * η / dist x y * (size φ * size ψ)) - 1 := by
  have hP := P52.wholePlane_probability
  have hm : ∀ (p : TestC) (c : ℝ),
      AEStronglyMeasurable (fun h : PlaneField => Real.cos (h p + c)) S01.wholePlaneLaw :=
    fun p c => (Real.measurable_cos.comp ((ev_meas p).add_const c)).aestronglyMeasurable
  have l1 : ∀ᵐ h ∂S01.wholePlaneLaw, Tendsto (fun n => Real.cos (h (approx η x φ n) + a)) atTop
      (𝓝 (wave φ a (S16.zoomReader h η x))) := by
    filter_upwards [approx_tendsto hη x φ] with h hh
    exact (Real.continuous_cos.tendsto _).comp (hh.add_const a)
  have l2 : ∀ᵐ h ∂S01.wholePlaneLaw, Tendsto (fun n => Real.cos (h (approx η y ψ n) + b)) atTop
      (𝓝 (wave ψ b (S16.zoomReader h η y))) := by
    filter_upwards [approx_tendsto hη y ψ] with h hh
    exact (Real.continuous_cos.tendsto _).comp (hh.add_const b)
  have t1 := tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
    (fun n => hm (approx η x φ n) a) (integrable_const _)
    (fun n => ae_of_all _ fun h => Real.abs_cos_le_one _) l1
  have t2 := tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
    (fun n => hm (approx η y ψ n) b) (integrable_const _)
    (fun n => ae_of_all _ fun h => Real.abs_cos_le_one _) l2
  have t3 := tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
    (fun n => (hm (approx η x φ n) a).mul (hm (approx η y ψ n) b)) (integrable_const _)
    (fun n => ae_of_all _ fun h => by
      show ‖Real.cos _ * Real.cos _‖ ≤ 1
      rw [norm_mul]
      exact mul_le_one₀ (Real.abs_cos_le_one _) (norm_nonneg _) (Real.abs_cos_le_one _))
    (l1.and l2 |>.mono fun h hh => hh.1.mul hh.2)
  refine le_of_tendsto (t3.sub (t1.mul t2)).abs ?_
  filter_upwards [approx_facts hη x φ, approx_facts hη y ψ] with n ⟨p0, p1, p2⟩ ⟨q0, q1, q2⟩
  exact two_waves _ _ p0 q0 a b _
    (cov_bound (dist_pos.2 hxy) rfl h8 hη.le _ _ p2 q2 q0 p1 q1)

theorem zoom_preserving {η : ℝ} (hη : 0 < η) (x : ℂ) :
    MeasurePreserving (fun h => S16.zoomReader h η x) S01.wholePlaneLaw
      (S01.wholePlaneLaw.map (restrictField S16.unitWindow)) :=
  ⟨measurable_zoomReader hη x, zoomReader_law hη x⟩

theorem zoom_decor {x y : ℂ} (hxy : x ≠ y) {u v : Fld S16.unitWindow → ℝ}
    (hu : Measurable u) (hv : Measurable v)
    (hub : Bornology.IsBounded (range u)) (hvb : Bornology.IsBounded (range v)) :
    Tendsto (fun η => ∫ h, u (S16.zoomReader h η x) * v (S16.zoomReader h η y) ∂S01.wholePlaneLaw)
      (𝓝[>] (0 : ℝ))
      (𝓝 ((∫ h, u h ∂S01.wholePlaneLaw.map (restrictField S16.unitWindow)) *
        ∫ h, v h ∂S01.wholePlaneLaw.map (restrictField S16.unitWindow))) := by
  have hP := P52.wholePlane_probability
  set μ := S01.wholePlaneLaw.map (restrictField S16.unitWindow) with hμ
  have hμp : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff
    (Lib.N2_3R.measurable_restrictField le_top).aemeasurable).2 inferInstance
  have hL : ∀ {w : Fld S16.unitWindow → ℝ}, Measurable w → Bornology.IsBounded (range w) →
      MemLp w 2 μ := fun {w} hw hb => by
    obtain ⟨C, hC⟩ := hb.exists_norm_le
    exact MemLp.of_bound hw.aestronglyMeasurable C (ae_of_all _ fun h => hC _ ⟨h, rfl⟩)
  have hr : range ((↑) : Ioi (0 : ℝ) → ℝ) ∈ 𝓝[>] (0 : ℝ) := by
    rw [Subtype.range_coe]; exact self_mem_nhdsWithin
  refine (tendsto_comap'_iff hr).1 ?_
  refine decor (X := fun η : Ioi (0 : ℝ) => fun h => S16.zoomReader h η.1 x)
    (Y := fun η : Ioi (0 : ℝ) => fun h => S16.zoomReader h η.1 y)
    (fun η => zoom_preserving η.2 x) (fun η => zoom_preserving η.2 y) (fun φ ψ a b => ?_)
    (hL hu hub) (hL hv hvb)
  refine (tendsto_comap'_iff (m := fun η : ℝ => ∫ h, wave φ a (S16.zoomReader h η x) *
    wave ψ b (S16.zoomReader h η y) ∂S01.wholePlaneLaw) hr).2 ?_
  have hd : 0 < dist x y := dist_pos.2 hxy
  have hb : Tendsto (fun η : ℝ => Real.exp (8 * η / dist x y * (size φ * size ψ)) - 1)
      (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous fun η : ℝ => Real.exp (8 * η / dist x y * (size φ * size ψ)) - 1 := by
      fun_prop
    have h1 := hc.tendsto 0
    simp only [mul_zero, zero_div, zero_mul, Real.exp_zero, sub_self] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hb
  have hsm : ∀ᶠ η : ℝ in 𝓝[>] 0, η < dist x y / 8 :=
    nhdsWithin_le_nhds (Iio_mem_nhds (by positivity))
  filter_upwards [hsm, self_mem_nhdsWithin] with η h1 h2
  have hη : 0 < η := h2
  have m1 : ∀ (z : ℂ) (χ : Test S16.unitWindow) (c : ℝ),
      ∫ h, wave χ c h ∂μ = ∫ h, wave χ c (S16.zoomReader h η z) ∂S01.wholePlaneLaw :=
    fun z χ c => by
      rw [hμ, ← zoomReader_law hη z, integral_map (measurable_zoomReader hη z).aemeasurable
        (measurable_wave χ c).aestronglyMeasurable]
  rw [m1 x φ a, m1 y ψ b, Real.dist_eq]
  exact zoom_waves hxy hη (by linarith) φ ψ a b

theorem U8_6a_of : CriticalFK.S16.U8_6a := by
  have hP := P52.wholePlane_probability
  refine ⟨fun x η hη _ => ⟨measurable_zoomReader hη x, zoomReader_law hη x, ?_⟩,
    fun x y _ _ hxy u v hu hv hub hvb => zoom_decor hxy hu hv hub hvb⟩
  have hgood := (L2_2_proved ⊤ S01.wholePlaneLaw hP P52.wholePlane_localAC).1.2.1
  filter_upwards [mass_zoom hη x, hgood] with h h1 h2
  have hpos : 0 < S01.criticalChaos h (Metric.ball x (η / 4)) :=
    h2.2.2 _ Metric.isOpen_ball (fun _ _ => trivial) ⟨x, Metric.mem_ball_self (by positivity)⟩
  have hfin : S01.criticalChaos h (Metric.ball x (η / 4)) < ∞ :=
    (measure_mono Metric.ball_subset_closedBall).trans_lt
      (h2.1.2 _ (isCompact_closedBall _ _) fun _ _ => trivial)
  have h3 : (S01.criticalChaos h (Metric.ball x (η / 4))).toReal =
      η ^ 4 * Real.exp (2 * quantumCircle h x η) * S16.unitMass (S16.zoomReader h η x) := by
    rw [h1, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, S16.unitMass]
    congr 1
    rw [mul_add, Real.exp_add]
    congr 1
    rw [show 2 * (2 * Real.log η) = ((4 : ℕ) : ℝ) * Real.log η by push_cast; ring,
      Real.exp_nat_mul, Real.exp_log hη]
  have h4 : 0 < S16.unitMass (S16.zoomReader h η x) := by
    have h5 := ENNReal.toReal_pos hpos.ne' hfin.ne
    rw [h3] at h5
    exact pos_of_mul_pos_right h5 (by positivity)
  refine ⟨h4, hpos, hfin, h3, ?_⟩
  rw [h3, Real.log_mul (by positivity) h4.ne', Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_exp, Real.log_pow, one_div η, Real.log_inv]
  push_cast; ring

end CriticalFK.P356
