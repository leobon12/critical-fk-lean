import CriticalFK.P93Plane
import CriticalFK.P40Reference
import MoT.S03F4

/-! Cameron–Martin for the difference of two circle averages of the
whole-plane field: the tilt by `λ √2 (h_ρ(x) - h_4(0))` is a shift by an
explicit continuous function. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.S03F1 MoT.S03F4
open LQGMetric (circleAvg)
open LQGMetric.CircleAvg
open scoped NNReal ENNReal Classical

namespace CriticalFK.P93


theorem W_gauss : IsGauss ⊤ (pinKer kerC circ) W id := (gauss_circ_iff measurable_id).2
  P40.wholePlaneLaw_normalized

theorem W_free : IsFree ⊤ kerC W id := (free_plane_iff measurable_id).2 P40.wholePlaneLaw_normalized.1

theorem W_cg : CG ⊤ W id := (cg_of_gauss W_gauss).1

/-- The uniform law on a circle. -/
abbrev pc (z : ℂ) (r : ℝ) : Measure ℂ := QuantumZipper.circleUnif z r

variable {z : ℂ} {r : ℝ}

theorem pc_norm (hr : 0 < r) (z : ℂ) : ∀ᵐ w ∂pc z r, ‖w - z‖ = r := by
  simpa [abs_of_pos hr] using QuantumZipper.CircleMV.ae_circleUnif z r

theorem pot_pc (hr : 0 < r) (z w : ℂ) : pot kerC (pc z r) w = -circLog z r w := by
  have h := QuantumZipper.integral_log_norm_sub_circleUnif z w hr
  rw [circLog_eq_log_max hr, max_comm, ← max_comm, ← h, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  simp [kerC, norm_sub_rev]

theorem pc_isPin (hr : 0 < r) (z : ℂ) : IsPin ⊤ (pc z r) := by
  refine ⟨inferInstance, ⟨‖z‖ + r, (pc_norm hr z).mono fun w hw => ?_⟩,
    Eventually.of_forall fun w => subset_closure (mem_univ w), fun w => ?_, ?_⟩
  · have := norm_add_le z (w - z)
    rwa [add_sub_cancel, hw] at this
  · have := (QuantumZipper.CircleMV.integrable_log_norm_sub_circleUnif z w r).neg
    refine this.congr (Eventually.of_forall fun v => ?_)
    simp [kerC, norm_sub_rev]
  · rw [show pot kerC (pc z r) = fun w => -circLog z r w from funext (pot_pc hr z)]
    exact (continuous_circLog hr.ne' z).neg

theorem pc_averages (hr : 0 < r) (z : ℂ) : Averages kerC (pc z r) fun n => circBump n z r := by
  refine ⟨fun n w => circBump_nonneg _ _ _ _, fun n => integral_circBump _ _ _,
    ⟨‖z‖ + r + 2, fun n w hw => ?_⟩, fun R => ?_⟩
  · refine LQGMetric.CONF.circBump_eq_zero_of hr.le fun h => ?_
    have h1 := Metric.cthickening_subset_of_subset _
      (Metric.sphere_subset_closedBall (x := z) (ε := r)) h
    rw [cthickening_closedBall (by positivity) hr.le, mem_closedBall_iff_norm] at h1
    have h2 := scale_le n
    have h3 := norm_add_le z (w - z)
    rw [add_sub_cancel] at h3
    linarith
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have ht : Tendsto (fun n : ℕ => (2 : ℝ)⁻¹ ^ n / r) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹)
        (by norm_num)).div_const r
    filter_upwards [ht.eventually (gt_mem_nhds hε)] with n hn w _
    have h1 := abs_integral_bump_circLog_sub_le hr n z w
    have h2 : potT kerC (circBump n z r) w = _ := logPot_circBump n z r w
    rw [Real.dist_eq, h2, pot_pc hr]
    refine lt_of_le_of_lt (le_trans (le_of_eq ?_) h1) hn
    congr 1; ring

/-- The mollified averages converge in `L²`. -/
theorem l2_circ (hr : 0 < r) (z : ℂ) :
    Tendsto (fun n => eLpNorm (fun h : PlaneField => h (circBump n z r) - circleAvg h r z) 2 W)
      atTop (𝓝 0) := by
  obtain ⟨-, X, hX, -⟩ := free_pin .plane (pc_isPin hr z) W_free
  have h1 : Tendsto (fun n => eLpNorm (fun h : PlaneField => h (circBump n z r) - X h) 2 W)
      atTop (𝓝 0) := hX.lim _ (pc_averages hr z)
  have hs : ∀ n, AEStronglyMeasurable (fun h : PlaneField => h (circBump n z r) - X h) W :=
    fun n => ((measurable_eval _).aemeasurable.sub hX.meas).aestronglyMeasurable
  have h2 : TendstoInMeasure W (fun n (h : PlaneField) => h (circBump n z r) - X h) atTop
      fun _ => (0 : ℝ) := by
    refine tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero hs aestronglyMeasurable_const ?_
    refine h1.congr fun n => ?_
    congr 1; funext ω; simp
  obtain ⟨ns, hns, h3⟩ := h2.exists_seq_tendsto_ae
  have he : X =ᵐ[W] fun h => circleAvg h r z := by
    filter_upwards [h3, ae_tendsto_mollAvg P40.wholePlaneLaw_normalized.1 z hr] with h a b
    obtain ⟨c, hc⟩ := b
    have e : circleAvg h r z = c := circleAvg_eq_of_tendsto hc
    rw [e]
    have h5 := (hc.comp hns.tendsto_atTop).sub a
    simp only [Function.comp_def, mollAvg_eq, id, sub_sub_cancel, sub_zero] at h5
    exact tendsto_nhds_unique tendsto_const_nhds h5
  refine h1.congr fun n => eLpNorm_congr_ae ?_
  filter_upwards [he] with h a
  rw [a]

/-- `√2 (h_ρ(x) - h_4(0))`: the semicircle average of the folded field. -/
def obs (x : ℂ) (ρ : ℝ) (h : PlaneField) : ℝ := √2 * (circleAvg h ρ x - circleAvg h 4 0)

/-- Its Cameron–Martin direction, modulo constants. -/
def dir (x : ℂ) (ρ : ℝ) (w : ℂ) : ℝ := √2 * (circLog 0 4 w - circLog x ρ w)

theorem continuous_dir (x : ℂ) {ρ : ℝ} (hρ : 0 < ρ) : Continuous (dir x ρ) :=
  ((continuous_circLog (by norm_num) 0).sub (continuous_circLog hρ.ne' x)).const_mul _

theorem measurable_obs (x : ℂ) (ρ : ℝ) : Measurable (obs x ρ) :=
  ((LQGMetric.measurable_circleAvg_left ρ x).sub
    (LQGMetric.measurable_circleAvg_left 4 0)).const_mul _

/-- The tests which approximate `obs`. -/
def tests (x : ℂ) (ρ : ℝ) (n : ℕ) : Test (⊤ : Window) :=
  √2 • (circBump n x ρ - circBump n 0 4 : LQGMetric.TestC)

theorem tests_apply (h : PlaneField) (x : ℂ) (ρ : ℝ) (n : ℕ) :
    h (tests x ρ n) = √2 * (h (circBump n x ρ) - h (circBump n 0 4)) := by
  change h (√2 • (circBump n x ρ - circBump n 0 4 : LQGMetric.TestC)) = _
  rw [map_smul, map_sub, smul_eq_mul]

theorem tests_neutral (x : ℂ) (ρ : ℝ) (n : ℕ) : tests x ρ n ∈ neutral (⊤ : Window) := by
  change ∫ z, √2 * (circBump n x ρ z - circBump n 0 4 z) = 0
  rw [integral_const_mul, integral_sub (integrable_test (circBump n x ρ))
    (integrable_test (circBump n 0 4)), integral_circBump, integral_circBump]
  simp

theorem l2_obs (x : ℂ) {ρ : ℝ} (hρ : 0 < ρ) :
    Tendsto (fun n => eLpNorm (fun h : PlaneField => h (tests x ρ n) - obs x ρ h) 2 W)
      atTop (𝓝 0) := by
  have h1 := ((l2_circ hρ x).add (l2_circ (by norm_num : (0 : ℝ) < 4) 0))
  have h2 := ENNReal.Tendsto.const_mul (a := ‖√2‖ₑ) h1 (Or.inr enorm_ne_top)
  rw [add_zero, mul_zero] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => bot_le) fun n => ?_
  have e : (fun h : PlaneField => h (tests x ρ n) - obs x ρ h) =
      √2 • ((fun h : PlaneField => h (circBump n x ρ) - circleAvg h ρ x) -
        fun h : PlaneField => h (circBump n 0 4) - circleAvg h 4 0) := by
    funext h
    simp only [tests_apply, obs, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
  have hm : ∀ (z : ℂ) (r : ℝ), AEStronglyMeasurable
      (fun h : PlaneField => h (circBump n z r) - circleAvg h r z) W := fun z r =>
    ((measurable_eval _).sub (LQGMetric.measurable_circleAvg_left r z)).aestronglyMeasurable
  change eLpNorm _ 2 W ≤ _
  rw [e, eLpNorm_const_smul]
  gcongr
  exact eLpNorm_sub_le (hm _ _) (hm _ _) (by norm_num)

theorem W_cg0 : CG (neutral ⊤) W id := ⟨W_cg.prob, W_cg.meas, fun φ _ => W_cg.gauss φ trivial⟩

theorem memLp_obs (x : ℂ) {ρ : ℝ} (hρ : 0 < ρ) : MemLp (obs x ρ) 2 W := by
  obtain ⟨n, hn⟩ := ((l2_obs x hρ).eventually (gt_mem_nhds ENNReal.zero_lt_top)).exists
  have h1 : MemLp (fun h : PlaneField => h (tests x ρ n) - obs x ρ h) 2 W :=
    ⟨((measurable_eval _).sub (measurable_obs x ρ)).aestronglyMeasurable, hn⟩
  exact ((W_cg.memLp (φ := tests x ρ n) trivial).sub h1).ae_eq
    (Eventually.of_forall fun ω => by simp)

theorem dir_neutral (x : ℂ) {ρ : ℝ} (hρ : 0 < ρ) : IsDir (neutral ⊤) W id (dir x ρ) (obs x ρ) := by
  refine ⟨(measurable_obs x ρ).aemeasurable, ⟨tests x ρ, tests_neutral x ρ, l2_obs x hρ⟩,
    fun φ hφ => ?_⟩
  have hK := ker_kerC (⊤ : Window)
  have h1 := lim_mul W_cg0 (tests_neutral x ρ) (memLp_obs x hρ) (W_cg0.memLp hφ) (l2_obs x hρ)
  have hG := isFree_iff_gau.1 W_free
  have t : ∀ {z : ℂ} {r : ℝ}, 0 < r → Tendsto (fun n => pair kerC φ (circBump n z r)) atTop
      (𝓝 (∫ w, φ w * pot kerC (pc z r) w)) := fun hr =>
    (pc_averages hr _).test_lim hK (good_of_pin .plane (pc_isPin hr _)) φ
  have h2 := ((t hρ (z := x)).sub (t (by norm_num : (0 : ℝ) < 4) (z := 0))).const_mul √2
  have e : ∀ n, ∫ h : PlaneField, id h (tests x ρ n) * id h φ ∂W =
      √2 * (pair kerC φ (circBump n x ρ) - pair kerC φ (circBump n 0 4)) := fun n => by
    rw [hG.mul hK (tests_neutral x ρ n) hφ]
    change pair kerC (√2 • (circBump n x ρ - circBump n 0 4 : LQGMetric.TestC) : Test (⊤ : Window)) φ = _
    rw [pair_symm hK φ (circBump n x ρ), pair_symm hK φ (circBump n 0 4),
      pair_smul_left hK, sub_eq_add_neg, ← neg_one_smul ℝ (circBump n 0 4 : LQGMetric.TestC)]
    have a1 := pair_add_left hK (circBump n x ρ : Test (⊤ : Window))
      ((-1 : ℝ) • (circBump n 0 4 : Test (⊤ : Window))) φ
    have a2 := pair_smul_left hK (-1) (circBump n 0 4 : Test (⊤ : Window)) φ
    rw [a2] at a1
    refine (congrArg (√2 * ·) a1).trans ?_
    ring
  simp only [e] at h1
  refine (tendsto_nhds_unique h1 h2).trans ?_
  have hc : ∀ {z : ℂ} {r : ℝ}, 0 < r → Integrable fun w => φ w * pot kerC (pc z r) w :=
    fun hr => integrable_mul_cont φ (pc_isPin hr _).cont
  rw [← integral_sub (hc hρ) (hc (by norm_num)), ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  simp only [pot_pc hρ, pot_pc (by norm_num : (0 : ℝ) < 4), dir]
  ring

/-- **The tilt of the whole-plane law is a shift.** -/
theorem tilt_law (x : ℂ) {ρ : ℝ} (hρ : 0 < ρ) (lam : ℝ) : ∃ c : ℝ,
    tilt W (fun h => lam * obs x ρ h) (∫ h, (lam * obs x ρ h) ^ 2 ∂W) =
      W.map fun h => h + regular ⊤ fun w => lam * (dir x ρ w - c) := by
  have h1 : (0 : ℝ) < 1 := one_pos
  let f : C(ℂ, ℝ) := ⟨dir x ρ, continuous_dir x hρ⟩
  have hc : Tendsto (fun n => ∫ w, dir x ρ w * circBump n 0 1 w) atTop
      (𝓝 (Real.circleAverage f 0 1)) := by
    refine (tendsto_mollAvg_ofCont f 1 0).congr fun n => ?_
    rw [← integral_circBump_mul]
    exact integral_congr_ae (Eventually.of_forall fun w => mul_comm _ _)
  have hv : Tendsto (fun n => ∫ h : PlaneField, id h (circBump n 0 1) ^ 2 ∂W) atTop (𝓝 0) := by
    have h2 : Tendsto (fun n => eLpNorm (fun h : PlaneField => h (circBump n 0 1)) 2 W) atTop
        (𝓝 0) := by
      refine (l2_circ h1 0).congr fun n => eLpNorm_congr_ae ?_
      filter_upwards [P40.wholePlaneLaw_normalized.2] with h hh
      rw [show circleAvg h 1 0 = 0 from hh, sub_zero]
    have h3 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h2
    have h4 := h3.pow 2
    simp only [Function.comp_def, ENNReal.toReal_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow] at h4
    refine h4.congr fun n => ?_
    have hm := W_cg.memLp (φ := circBump n 0 1) trivial
    rw [show (fun h : PlaneField => h (circBump n 0 1)) = fun h : PlaneField => (id h : PlaneField) (circBump n 0 1) from rfl,
      eLpNorm_two hm, ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
      Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
  have hloc : LocallyIntegrableOn (dir x ρ) (points (⊤ : Window)) :=
    (continuous_dir x hρ).locallyIntegrable.locallyIntegrableOn _
  have hd := dir_pinned W_cg hloc (dir_neutral x hρ) (integral_circBump · 0 1) hv hc
  set c := Real.circleAverage f 0 1
  have hd' : IsDir ⊤ W id (fun w => lam * (dir x ρ w - c)) fun h => lam * obs x ρ h := by
    obtain ⟨φ, -, hl⟩ := hd.lim
    refine ⟨hd.meas.const_mul lam, ⟨fun n => lam • φ n, fun _ => trivial, ?_⟩, fun φ hφ => ?_⟩
    · have h2 := ENNReal.Tendsto.const_mul (a := ‖lam‖ₑ) hl (Or.inr enorm_ne_top)
      rw [mul_zero] at h2
      refine h2.congr fun n => ?_
      rw [← eLpNorm_const_smul]
      congr 1; funext h
      simp only [Pi.smul_apply, map_smul, smul_eq_mul]; ring
    · have h2 := hd.cov φ hφ
      simp only [mul_assoc]
      rw [integral_const_mul, integral_const_mul, h2]
  refine ⟨c, ?_⟩
  have h2 := law_field W_cg (((continuous_dir x hρ).sub continuous_const).const_mul lam
    |>.locallyIntegrable.locallyIntegrableOn _) hd'
  rwa [Measure.map_id] at h2

end CriticalFK.P93
