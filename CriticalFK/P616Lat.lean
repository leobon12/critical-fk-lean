import CriticalFK.P616Harm
import CriticalFK.P616Gauss

/-! P616, the lateral field of the disk against the one of the sphere (2): `halfLat` is the lateral field of the plane on the punctured disk plus the
independent random harmonic function `harm`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Real
namespace CriticalFK.P616
open MoT MoT.S03F1 CriticalFK.S49

/-- Radii which increase to 1. -/
def rad (k : ℕ) : ℝ := 1 - 1 / ((k : ℝ) + 2)
theorem rad_mem (k : ℕ) : 0 ≤ rad k ∧ rad k < 1 := by
  have h : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have h1 : 1 / ((k : ℝ) + 2) ≤ 1 := (div_le_one h).2 (by have := Nat.cast_nonneg (α := ℝ) k; linarith)
  exact ⟨sub_nonneg.2 h1, sub_lt_self _ (by positivity)⟩
theorem exists_rad {r : ℝ} (hr : r < 1) : ∃ k, r ≤ rad k := by
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 hr)
  refine ⟨k, ?_⟩
  have h2 : 1 / ((k : ℝ) + 2) ≤ 1 / ((k : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) (by linarith)
  unfold rad; linarith

theorem weight_summable {r : ℝ} (hr : 0 ≤ r) (h1 : r < 1) : Summable fun i : Mode => r ^ (i.1 + 1) := by
  have hg : Summable fun n : ℕ => r ^ (n + 1) := (summable_nat_add_iff 1).2 (summable_geometric_of_lt_one hr h1)
  have := Summable.mul_of_nonneg (f := fun n : ℕ => r ^ (n + 1)) (g := fun _ : Bool => (1 : ℝ)) hg (Summable.of_finite)
    (fun n => pow_nonneg hr _) fun _ => zero_le_one
  simpa only [mul_one] using this

/-- Coefficients for which the series converges in the whole disk. -/
def Fine (a : Mode → ℝ) : Prop := ∀ k, Summable fun i : Mode => |a i| * rad k ^ (i.1 + 1)
theorem ae_fine : ∀ᵐ a ∂iidGauss Mode, Fine a :=
  ae_all_iff.2 fun k => ae_summable (fun i => pow_nonneg (rad_mem k).1 _) (weight_summable (rad_mem k).1 (rad_mem k).2)

theorem Fine.bound {a : Mode → ℝ} {k : ℕ} {u : ℂ} (hu : ‖u‖ ≤ rad k) (i : Mode) :
    ‖a i * mode i u‖ ≤ |a i| * rad k ^ (i.1 + 1) := by
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left ((mode_le i u).trans (pow_le_pow_left₀ (norm_nonneg _) hu _)) (abs_nonneg _)

theorem Fine.cont {a : Mode → ℝ} (h : Fine a) : ContinuousOn (harm a) (Metric.ball 0 1) := by
  intro u hu
  obtain ⟨r, h1, h2⟩ := exists_between (mem_ball_zero_iff.1 hu)
  obtain ⟨k, hk⟩ := exists_rad h2
  have hc : ContinuousOn (harm a) (Metric.closedBall 0 (rad k)) :=
    continuousOn_tsum (fun i => (continuous_const.mul (mode_cont i)).continuousOn) (h k)
      fun i v hv => Fine.bound (mem_closedBall_zero_iff.1 hv) i
  exact (hc.continuousAt (Metric.closedBall_mem_nhds_of_mem (mem_ball_zero_iff.2 (h1.trans_le hk)))).continuousWithinAt

theorem Fine.abs_le {a : Mode → ℝ} (h : Fine a) {k : ℕ} {u : ℂ} (hu : ‖u‖ ≤ rad k) :
    |harm a u| ≤ ∑' i : Mode, |a i| * rad k ^ (i.1 + 1) := by
  have := tsum_of_norm_bounded (h k).hasSum (Fine.bound (a := a) hu)
  rwa [Real.norm_eq_abs] at this

/-- The support of a test is in a smaller disk. -/
theorem test_rad (φ : Test pWin) : ∃ k, ∀ z, φ z ≠ 0 → ‖z‖ ≤ rad k := by
  rcases (tsupport φ).eq_empty_or_nonempty with he | hne
  · exact ⟨0, fun z hz => absurd (subset_tsupport _ hz) (by rw [he]; exact notMem_empty z)⟩
  · obtain ⟨w, hw, hm⟩ := (φ.hasCompactSupport : IsCompact (tsupport φ)).exists_isMaxOn hne continuous_norm.continuousOn
    obtain ⟨k, hk⟩ := exists_rad (P603.mem_p.1 (φ.tsupport_subset hw)).2
    exact ⟨k, fun z hz => (hm (subset_tsupport _ hz)).trans hk⟩

def coef (φ : Test pWin) (i : Mode) : ℝ := ∫ z, mode i z * φ z

theorem mode_int (φ : Test pWin) (i : Mode) : Integrable fun z => mode i z * φ z :=
  ((mode_cont i).mul φ.continuous).integrable_of_hasCompactSupport φ.hasCompactSupport.mul_left

theorem Fine.pairing {a : Mode → ℝ} (h : Fine a) (φ : Test pWin) : HasSum (fun i => a i * coef φ i) (∫ z, harm a z * φ z) := by
  obtain ⟨k, hk⟩ := test_rad φ
  have hb (i : Mode) (z : ℂ) : ‖a i * (mode i z * φ z)‖ ≤ |a i| * rad k ^ (i.1 + 1) * |φ z| := by
    by_cases hz : φ z = 0
    · simp [hz]
    · rw [← mul_assoc, norm_mul]
      exact mul_le_mul_of_nonneg_right (Fine.bound (hk z hz) i) (abs_nonneg _)
  have key := hasSum_integral_of_dominated_convergence (μ := volume) (F := fun (i : Mode) z => a i * (mode i z * φ z))
    (f := fun z => harm a z * φ z) (fun i z => |a i| * rad k ^ (i.1 + 1) * |φ z|)
    (fun i => ((mode_int φ i).const_mul _).aestronglyMeasurable) (fun i => Eventually.of_forall (hb i))
    (Eventually.of_forall fun z => (h k).mul_right _)
    (by simp only [tsum_mul_right]; exact (integrable_test φ).abs.const_mul _)
    (Eventually.of_forall fun z => by
      by_cases hz : φ z = 0
      · simp only [hz, mul_zero]; exact hasSum_zero
      · have := ((h k).of_norm_bounded (Fine.bound (a := a) (hk z hz))).hasSum.mul_right (φ z)
        simp only [mul_assoc] at this
        exact this)
  simp only [integral_const_mul] at key
  exact key

theorem coef_sq (φ : Test pWin) : HasSum (fun i => coef φ i ^ 2) (pair P603.mixK φ φ) := by
  obtain ⟨k, hk⟩ := test_rad φ
  have h0 := (rad_mem k).1
  have hi : Integrable fun p : ℂ × ℂ => |φ p.1| * |φ p.2| := (integrable_test φ).abs.mul_prod (integrable_test φ).abs
  have hw := weight_summable h0 (rad_mem k).2
  have key := hasSum_integral_of_dominated_convergence (μ := (volume : Measure ℂ).prod volume)
    (F := fun (i : Mode) (p : ℂ × ℂ) => (mode i p.1 * φ p.1) * (mode i p.2 * φ p.2))
    (f := fun p => P603.mixK p.1 p.2 * φ p.1 * φ p.2) (fun i p => rad k ^ (i.1 + 1) * (|φ p.1| * |φ p.2|))
    (fun i => ((mode_int φ i).mul_prod (mode_int φ i)).aestronglyMeasurable)
    (fun i => Eventually.of_forall fun p => by
      by_cases h1 : φ p.1 = 0
      · simp [h1]
      by_cases h2 : φ p.2 = 0
      · simp [h2]
      have a1 := (mode_le i p.1).trans (pow_le_pow_left₀ (norm_nonneg _) (hk _ h1) _)
      have a2 := (mode_le i p.2).trans (pow_le_one₀ (norm_nonneg _) ((hk _ h2).trans (rad_mem k).2.le))
      have a3 := mul_le_mul a1 a2 (abs_nonneg _) (pow_nonneg h0 _)
      rw [mul_one] at a3
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, mul_mul_mul_comm]
      exact mul_le_mul_of_nonneg_right a3 (by positivity))
    (Eventually.of_forall fun p => hw.mul_right _)
    (by simp only [tsum_mul_right]; exact hi.const_mul _)
    (Eventually.of_forall fun p => by
      by_cases h1 : φ p.1 = 0
      · simp only [h1, mul_zero, zero_mul]; exact hasSum_zero
      by_cases h2 : φ p.2 = 0
      · simp only [h2, mul_zero]; exact hasSum_zero
      have := ((mode_sum ((hk _ h1).trans_lt (rad_mem k).2) ((hk _ h2).trans (rad_mem k).2.le)).mul_right (φ p.1)).mul_right (φ p.2)
      refine this.congr_fun fun i => ?_
      ring)
  rw [pair_prod P603.ker_mix]
  refine key.congr_fun fun i => ?_
  rw [integral_prod_mul (fun z => mode i z * φ z) fun z => mode i z * φ z, sq]; rfl

end CriticalFK.P616
