import CriticalFK.P201FarDet
import CriticalFK.P201Near
import CriticalFK.P201EvMeas

/-! P201: **the line of a node stays near to a boundary ray which it touches**, in the picture of a
conformal map with a small image, with a large probability. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace IGBlueprint
open IGBlueprint.Lib
open scoped ENNReal Classical
namespace CriticalFK.P201
open CriticalFK.P25

/-- The points of the line in the half-plane. -/
def Lp (c : Curve) : Set ℂ := H ∩ c.finiteTrace

/-- The line meets a closed ball. -/
theorem meas_hits (z : ℂ) (ρ : ℝ) : MeasurableSet {c : Curve | (closedBall z ρ ∩ c.finiteTrace).Nonempty} := by
  have h1 : MeasurableSet {c : Curve | closedBall z ρ ∩ c.finiteTrace ⊆ ∅} :=
    N4_7Meas.measurableSet_sub (isCompact_closedBall z ρ) isOpen_empty
  have e : {c : Curve | (closedBall z ρ ∩ c.finiteTrace).Nonempty} = {c : Curve | closedBall z ρ ∩ c.finiteTrace ⊆ ∅}ᶜ := by
    ext c; simp only [mem_ofPred_eq, mem_compl_iff, subset_empty_iff, nonempty_iff_ne_empty]
  rw [e]; exact h1.compl

/-- The line meets an open set. -/
theorem hits_iff {s : ℕ → ℂ} (hs : Dq s) {O : Set ℂ} (hO : IsOpen O) (hOH : O ⊆ H) (c : Curve) :
    (∃ w ∈ Lp c, w ∈ O) ↔ ∃ i j : ℕ, closedBall (s i) (1 / ((j : ℝ) + 1)) ⊆ O ∧
      (closedBall (s i) (1 / ((j : ℝ) + 1)) ∩ c.finiteTrace).Nonempty := by
  constructor
  · rintro ⟨w, hw, hwO⟩
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hO w hwO
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt (show 0 < ε / 2 by positivity)
    have hj0 : 0 < 1 / ((j : ℝ) + 1) := by positivity
    obtain ⟨i, hi⟩ := hs.dense (O ∩ ball w (1 / ((j : ℝ) + 1))) (hO.inter isOpen_ball) (inter_subset_left.trans hOH)
      ⟨w, hwO, mem_ball_self hj0⟩
    refine ⟨i, j, fun z hz => hb (mem_ball.2 ?_), w, ?_, hw.2⟩
    · have h1 := mem_closedBall.1 hz
      have h2 := mem_ball.1 hi.2
      linarith [dist_triangle z (s i) w]
    · rw [mem_closedBall, dist_comm]; exact (mem_ball.1 hi.2).le
  · rintro ⟨i, j, h1, w, hw, hwc⟩
    exact ⟨w, ⟨hOH (h1 hw), hwc⟩, h1 hw⟩

/-- Joint measurability. -/
theorem meas_Bz (F : ℂ → ℂ) (θ r : ℝ) : MeasurableSet {q : Curve × ℂ | Bz F θ r (Lp q.1) q.2} := by
  obtain ⟨s, hs, -⟩ := exists_dq I_mem_H
  have e0 : ∀ (c : Curve) (z : ℂ), (∃ w ∈ Lp c, dist w z.re < 4 * z.im) ↔ ∃ i j : ℕ,
      (1 / ((j : ℝ) + 1) < (s i).im ∧ dist (s i) z.re + 1 / ((j : ℝ) + 1) < 4 * z.im) ∧
        (closedBall (s i) (1 / ((j : ℝ) + 1)) ∩ c.finiteTrace).Nonempty := fun c z => by
    constructor
    · rintro ⟨w, hw, hd⟩
      have hw0 : 0 < w.im := hw.1
      obtain ⟨j, hj⟩ := exists_nat_one_div_lt (show 0 < min (w.im / 2) ((4 * z.im - dist w z.re) / 2) from
        lt_min (by linarith) (by linarith))
      have hj0 : 0 < 1 / ((j : ℝ) + 1) := by positivity
      obtain ⟨i, hi⟩ := hs.dense (H ∩ ball w (1 / ((j : ℝ) + 1))) (QuantumZipper.isOpen_H.inter isOpen_ball)
        inter_subset_left ⟨w, hw.1, mem_ball_self hj0⟩
      have h1 := lt_min_iff.1 hj
      have h2 := mem_ball.1 hi.2
      refine ⟨i, j, ⟨?_, ?_⟩, w, by rw [mem_closedBall, dist_comm]; exact h2.le, hw.2⟩
      · have h3 := (Complex.abs_im_le_norm (s i - w)).trans (le_of_eq (dist_eq_norm _ _).symm)
        rw [Complex.sub_im, abs_le] at h3
        linarith [h3.1]
      · linarith [dist_triangle (s i) w z.re]
    · rintro ⟨i, j, ⟨h1, h2⟩, w, hw, hwc⟩
      rw [mem_closedBall] at hw
      refine ⟨w, ⟨?_, hwc⟩, by linarith [dist_triangle w (s i) z.re]⟩
      have h3 := (Complex.abs_im_le_norm (w - s i)).trans (le_of_eq (dist_eq_norm _ _).symm)
      rw [Complex.sub_im, abs_le] at h3
      show 0 < w.im
      linarith [h3.1]
  have e : {q : Curve × ℂ | Bz F θ r (Lp q.1) q.2} = {q : Curve × ℂ | r < kq θ * sz F q.2} ∪
      ((⋃ (i : ℕ) (j : ℕ), ({q : Curve × ℂ | 1 / ((j : ℝ) + 1) < (s i).im ∧
        dist (s i) (q.2.re : ℂ) + 1 / ((j : ℝ) + 1) < 4 * q.2.im} ∩
          Prod.fst ⁻¹' {c : Curve | (closedBall (s i) (1 / ((j : ℝ) + 1)) ∩ c.finiteTrace).Nonempty})) ∩
        {q : Curve × ℂ | r < kq θ * sz F q.2 * (|q.2.re| / q.2.im) ^ θ}) := by
    ext q
    simp only [Bz, e0, mem_ofPred_eq, mem_union, mem_iUnion, mem_inter_iff, mem_preimage]
  have hsz : Measurable fun q : Curve × ℂ => sz F q.2 := (meas_sz F).comp measurable_snd
  have hreR : Measurable fun q : Curve × ℂ => q.2.re := Complex.measurable_re.comp measurable_snd
  have hre : Measurable fun q : Curve × ℂ => (q.2.re : ℂ) := Complex.measurable_ofReal.comp hreR
  have him : Measurable fun q : Curve × ℂ => q.2.im := Complex.measurable_im.comp measurable_snd
  have habs : Measurable fun q : Curve × ℂ => |q.2.re| := continuous_abs.measurable.comp hreR
  rw [e]
  refine (measurableSet_lt measurable_const (hsz.const_mul _)).union
    ((MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun j => ?_).inter
      (measurableSet_lt measurable_const ((hsz.const_mul _).mul ((habs.div him).pow_const _))))
  exact ((MeasurableSet.const _).inter (measurableSet_lt ((measurable_const.dist hre).add measurable_const)
    (him.const_mul 4))).inter (measurable_fst (meas_hits _ _))

variable {α C l r : ℝ}

/-- The constant of the estimate. -/
def Kd (α C : ℝ) : ℝ := (4 * C + 1) * kq (α / 2) ^ 2

theorem Kd_nonneg (hE : Est α C) : 0 ≤ Kd α C := by have := hE.one; unfold Kd; positivity

theorem prob_Bz (hE : Est α C) (hw : Wt l r) {F : ℂ → ℂ} (hn : ∀ z ∈ H, deriv F z ≠ 0) {ρ : ℝ} (hρ : 0 < ρ)
    {z : ℂ} (hz : z ∈ H) :
    ln l r {c | Bz F (α / 2) ρ (Lp c) z} ≤ ENNReal.ofReal (Kd α C / ρ ^ 2) * ENNReal.ofReal (sz F z ^ 2) := by
  have hC := hE.one
  have hα := hE.pos
  have hα1 := hE.le
  have hl : -2 < l := by rcases hw.1 with e | e <;> rw [e] <;> norm_num
  have hr : -2 < r := by rcases hw.2 with e | e <;> rw [e] <;> norm_num
  have hP := ln_prob hl hr
  have hz0 : 0 < z.im := hz
  have hκ := kq_pos (by linarith : 0 < α / 2)
  set κ := kq (α / 2) with hκd
  have hs : 0 < sz F z := mul_pos hz0 (norm_pos_iff.2 (hn z hz))
  set t := κ * sz F z / ρ with ht
  have ht0 : 0 < t := by positivity
  rw [← ENNReal.ofReal_mul (by have := Kd_nonneg hE; positivity)]
  have e0 : Kd α C / ρ ^ 2 * sz F z ^ 2 = (4 * C + 1) * t ^ 2 := by
    unfold Kd; rw [← hκd, ht]; field_simp
  rw [e0]
  by_cases hc : ρ < κ * sz F z
  · refine prob_le_one.trans ?_
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : 1 ≤ t := by rw [ht, one_le_div₀ hρ]; exact hc.le
    nlinarith [mul_le_mul h1 h1 zero_le_one ht0.le]
  by_cases hc2 : ρ < κ * sz F z * (|z.re| / z.im) ^ (α / 2)
  swap
  · have : {c | Bz F (α / 2) ρ (Lp c) z} = ∅ := eq_empty_of_forall_notMem fun c h => by
      rcases h with h | h
      · exact hc h
      · exact hc2 h.2
    rw [this, measure_empty]; exact zero_le
  have hx0 : z.re ≠ 0 := fun e => by
    rw [e, abs_zero, zero_div, Real.zero_rpow (by linarith), mul_zero] at hc2; linarith
  have hx : 0 < |z.re| := abs_pos.2 hx0
  have hest := hE.est l r hw z.re hx0 (4 * z.im / |z.re|) (by positivity)
  rw [div_mul_cancel₀ _ hx.ne'] at hest
  refine (measure_mono fun c hcB => ?_).trans ((ENNReal.ofReal_le_ofReal hest).trans' (ofReal_measureReal).ge |>.trans
    (ENNReal.ofReal_le_ofReal ?_))
  · obtain ⟨⟨w, hw, hd⟩, -⟩ := hcB.resolve_left hc
    exact ⟨w, hw.2, by rw [← dist_eq_norm]; exact hd.le⟩
  · have e1 : (z.im / |z.re|) ^ (α / 2) ≤ t := by
      have : (z.im / |z.re|) ^ (α / 2) = ((|z.re| / z.im) ^ (α / 2))⁻¹ := by
        rw [← Real.inv_rpow (by positivity), inv_div]
      have h5 : 0 < (|z.re| / z.im) ^ (α / 2) := by positivity
      rw [this, inv_le_iff_one_le_mul₀ h5, ht, div_mul_eq_mul_div, one_le_div₀ hρ]
      exact hc2.le
    have e2 : (z.im / |z.re|) ^ α = ((z.im / |z.re|) ^ (α / 2)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; congr 1; push_cast; ring
    have h4 : (4 : ℝ) ^ α ≤ 4 := by
      calc (4 : ℝ) ^ α ≤ 4 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hα1
        _ = 4 := Real.rpow_one 4
    calc C * (4 * z.im / |z.re|) ^ α = C * (4 ^ α * ((z.im / |z.re|) ^ (α / 2)) ^ 2) := by
          rw [← e2, ← Real.mul_rpow (by norm_num) (by positivity), mul_div_assoc]
      _ ≤ C * (4 * t ^ 2) := by gcongr
      _ ≤ _ := by nlinarith [sq_nonneg t]

/-- The constant. -/
def Kf (α C : ℝ) : ℝ := 9 * Kd α C + 64

theorem Kf_nonneg (hE : Est α C) : 0 ≤ Kf α C := by have := Kd_nonneg hE; unfold Kf; positivity

/-- **The line stays near to the ray.** -/
theorem far_prob (hE : Est α C) (hw : Wt l r) {F : ℂ → ℂ} (hd : DifferentiableOn ℂ F H) (hi : InjOn F H)
    {s : ℝ} (hs : s = 1 ∨ s = -1) (hc : ∀ u : ℝ, 0 < s * u → ContinuousWithinAt F (insert (u : ℂ) H) u)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ln l r {c | ∃ w ∈ Lp c, ∀ u : ℝ, 0 < s * u → ρ ≤ ‖F w - F u‖} ≤
      ENNReal.ofReal (Kf α C / ρ ^ 2) * volume (F '' H) := by
  have hσ := hyp_sigma
  have hl : -2 < l := by rcases hw.1 with e | e <;> rw [e] <;> norm_num
  have hr : -2 < r := by rcases hw.2 with e | e <;> rw [e] <;> norm_num
  have hP := ln_prob hl hr
  have hK := Kd_nonneg hE
  have hn : ∀ z ∈ H, deriv F z ≠ 0 := fun z hz =>
    QuantumZipper.CA.Koebe.deriv_ne_zero_of_injOn QuantumZipper.isOpen_H hd hi hz
  by_cases hA : volume (F '' H) ≤ ENNReal.ofReal ((ρ / 8) ^ 2)
  swap
  · refine prob_le_one.trans ?_
    calc (1 : ℝ≥0∞) = ENNReal.ofReal (64 / ρ ^ 2) * ENNReal.ofReal ((ρ / 8) ^ 2) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]; congr 1; field_simp; norm_num
      _ ≤ _ := by
          refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) (not_le.1 hA).le
          unfold Kf; gcongr; linarith
  have hm := meas_Bz F (α / 2) ρ
  have e1 := Measure.prod_apply (μ := ln l r) (ν := hyp) hm
  have e2 := Measure.prod_apply_symm (μ := ln l r) (ν := hyp) hm
  have hint : ∫⁻ c, hyp {z | Bz F (α / 2) ρ (Lp c) z} ∂ln l r ≤
      ENNReal.ofReal (Kd α C / ρ ^ 2) * volume (F '' H) := by
    calc _ = ∫⁻ z, ln l r {c | Bz F (α / 2) ρ (Lp c) z} ∂hyp := e1.symm.trans e2
      _ ≤ ∫⁻ z, ENNReal.ofReal (Kd α C / ρ ^ 2) * ENNReal.ofReal (sz F z ^ 2) ∂hyp :=
          lintegral_mono_ae (ae_hyp fun z hz => prob_Bz hE hw hn hρ hz)
      _ = _ := by rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, area hd hi]
  have hsub : {c | ∃ w ∈ Lp c, ∀ u : ℝ, 0 < s * u → ρ ≤ ‖F w - F u‖} ⊆
      {c | ENNReal.ofReal (1 / 9) ≤ hyp {z | Bz F (α / 2) ρ (Lp c) z}} := by
    rintro c ⟨w, hw, h⟩
    obtain ⟨z₀, h0, h1⟩ := far_det hd hi hn (by linarith [hE.pos] : 0 < α / 2) (by linarith [hE.le]) hρ hA hs hc
      hw.1 hw h
    exact (hyp_ball h0).trans (measure_mono h1)
  have h1 := mul_meas_ge_le_lintegral (μ := ln l r) (measurable_measure_prodMk_left (ν := hyp) hm)
    (ENNReal.ofReal (1 / 9))
  have h2 := h1.trans hint
  have h9 : ENNReal.ofReal 9 * ENNReal.ofReal (1 / 9) = 1 := by
    rw [← ENNReal.ofReal_mul (by norm_num)]; norm_num
  calc _ ≤ ln l r {c | ENNReal.ofReal (1 / 9) ≤ hyp {z | Bz F (α / 2) ρ (Lp c) z}} := measure_mono hsub
    _ = ENNReal.ofReal 9 * (ENNReal.ofReal (1 / 9) *
        ln l r {c | ENNReal.ofReal (1 / 9) ≤ hyp {z | Bz F (α / 2) ρ (Lp c) z}}) := by rw [← mul_assoc, h9, one_mul]
    _ ≤ ENNReal.ofReal 9 * (ENNReal.ofReal (Kd α C / ρ ^ 2) * volume (F '' H)) := mul_le_mul' le_rfl h2
    _ = ENNReal.ofReal (9 * (Kd α C / ρ ^ 2)) * volume (F '' H) := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]
    _ ≤ _ := by
      refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
      unfold Kf; rw [← mul_div_assoc]; gcongr; linarith

end CriticalFK.P201
