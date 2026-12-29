import CriticalFK.P05CircleNested

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open LQGMetric DFGPS

namespace CriticalFK.P05

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {h : Ω → DistC} {H : ℝ → ℂ → Ω → ℝ}

/-- A space-scale cell, with its coarse circle enlarged by a fixed factor. -/
def circleBlock (H : ℝ → ℂ → Ω → ℝ) (ρ : ℝ) (w : ℂ)
    {R : NNReal} (t : BlkIdx R) (ω : Ω) : ℝ :=
  H (ρ * t.1.1) (w + ρ • t.1.2) ω - H (4 * ρ) w ω

lemma circleBlock_gaussian (hh : IsWholePlaneGFF h P)
    (hH : IsCircleAvgVersion h P H) {ρ : ℝ} (hρ : 0 < ρ) (w : ℂ) (R : NNReal) :
    IsGaussianProcess (circleBlock H ρ w (R := R)) P :=
  hH.isGaussianProcess hh (fun t : BlkIdx R =>
    ((⟨ρ * t.1.1, mul_pos hρ t.r_pos⟩, w + ρ • t.1.2),
      (⟨4 * ρ, show 0 < 4 * ρ by positivity⟩, w)))

lemma circleBlock_centered (hh : IsWholePlaneGFF h P)
    (hH : IsCircleAvgVersion h P H) {ρ : ℝ} (hρ : 0 < ρ) (w : ℂ)
    {R : NNReal} (t : BlkIdx R) : ∫ ω, circleBlock H ρ w t ω ∂P = 0 :=
  hH.integral_sub hh (mul_pos hρ t.r_pos) (by positivity) _ _

lemma circleBlock_cont (hH : IsCircleAvgVersion h P H)
    {ρ : ℝ} (hρ : 0 < ρ) (w : ℂ) (R : NNReal) (ω : Ω) :
    Continuous fun t : BlkIdx R => circleBlock H ρ w t ω := by
  have hc : Continuous (fun t : BlkIdx R =>
      (ρ * t.1.1, w + ρ • t.1.2)) := by fun_prop
  exact ((hH.cont ω).comp_continuous hc
    (fun t => ⟨mul_pos hρ t.r_pos, mem_univ _⟩)).sub continuous_const

lemma circleBlock_variance (hh : IsWholePlaneGFF h P)
    (hH : IsCircleAvgVersion h P H) {ρ : ℝ} (hρ : 0 < ρ) (w : ℂ)
    {R : NNReal} (t : BlkIdx R) :
    Var[circleBlock H ρ w t; P] ≤ Real.sqrt (16 + 4 * R) ^ 2 := by
  rw [Real.sq_sqrt (by positivity)]
  have ht := t.r_pos
  have ht1 := t.r_le
  have ht2 := t.half_le
  have hn := t.norm_le
  have hR : 0 ≤ (R : ℝ) := R.2
  refine (hH.variance_sub hh (mul_pos hρ ht) (by positivity) _ _).trans ?_
  rw [min_eq_left (by nlinarith), abs_of_nonpos (by nlinarith),
    add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hρ.le]
  have hfrac : (-(ρ * t.1.1 - 4 * ρ) + ρ * ‖t.1.2‖) / (ρ * t.1.1) ≤
      8 + 2 * R := by
    rw [div_le_iff₀ (mul_pos hρ ht)]
    have ha : ρ * ‖t.1.2‖ ≤ ρ * R := mul_le_mul_of_nonneg_left hn hρ.le
    have hb : ρ / 2 ≤ ρ * t.1.1 := by nlinarith
    have hc := mul_le_mul_of_nonneg_left hb hR
    nlinarith
  linarith

lemma circleBlock_increments (hh : IsWholePlaneGFF h P)
    (hH : IsCircleAvgVersion h P H) {ρ : ℝ} (hρ : 0 < ρ) (w : ℂ)
    {R : NNReal} (t t' : BlkIdx R) :
    ∫ ω, (circleBlock H ρ w t ω - circleBlock H ρ w t' ω) ^ 2 ∂P ≤
      4 ^ 2 * ‖blkPar t - blkPar t'‖ := by
  have e : (fun ω => (circleBlock H ρ w t ω - circleBlock H ρ w t' ω) ^ 2) =
      fun ω => (H (ρ * t.1.1) (w + ρ • t.1.2) ω -
        H (ρ * t'.1.1) (w + ρ • t'.1.2) ω) ^ 2 := by
    funext ω
    simp only [circleBlock]
    ring
  rw [e]
  refine (hH.integral_sq_sub hh (mul_pos hρ t.r_pos)
    (mul_pos hρ t'.r_pos) _ _).trans ?_
  have n0 := norm_le_pi_norm (blkPar t - blkPar t') 0
  have n1 := norm_le_pi_norm (blkPar t - blkPar t') 1
  have n2 := norm_le_pi_norm (blkPar t - blkPar t') 2
  have e0 : (blkPar t - blkPar t') 0 = t.1.1 - t'.1.1 := by simp [blkPar]
  have e1 : (blkPar t - blkPar t') 1 = t.1.2.re - t'.1.2.re := by simp [blkPar]
  have e2 : (blkPar t - blkPar t') 2 = t.1.2.im - t'.1.2.im := by simp [blkPar]
  rw [e0, Real.norm_eq_abs] at n0
  rw [e1, Real.norm_eq_abs] at n1
  rw [e2, Real.norm_eq_abs] at n2
  set n := ‖blkPar t - blkPar t'‖
  have hz : ‖t.1.2 - t'.1.2‖ ≤ 2 * n := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp only [Complex.sub_re, Complex.sub_im]
    linarith
  have hm : ρ / 2 ≤ min (ρ * t.1.1) (ρ * t'.1.1) := by
    have := t.half_le
    have := t'.half_le
    exact le_min (by nlinarith) (by nlinarith)
  rw [← mul_sub, abs_mul, abs_of_pos hρ, add_sub_add_left_eq_sub,
    ← smul_sub, norm_smul, Real.norm_of_nonneg hρ.le]
  calc 2 * ((ρ * |t.1.1 - t'.1.1| + ρ * ‖t.1.2 - t'.1.2‖) /
        min (ρ * t.1.1) (ρ * t'.1.1))
      ≤ 2 * ((ρ * |t.1.1 - t'.1.1| + ρ * ‖t.1.2 - t'.1.2‖) / (ρ / 2)) := by
          gcongr
    _ ≤ 4 ^ 2 * n := by
      have hn : 0 ≤ n := norm_nonneg _
      have hf : (ρ * |t.1.1 - t'.1.1| + ρ * ‖t.1.2 - t'.1.2‖) / (ρ / 2) ≤
          6 * n := by
        rw [div_le_iff₀ (half_pos hρ)]
        nlinarith [mul_le_mul_of_nonneg_left n0 hρ.le,
          mul_le_mul_of_nonneg_left hz hρ.le]
      linarith

lemma circleBlock_esup (hh : IsWholePlaneGFF h P)
    (hH : IsCircleAvgVersion h P H) {ρ : ℝ} (hρ : 0 < ρ)
    (w : ℂ) (R : NNReal) (s : ℝ) (hs : s = 1 ∨ s = -1) :
    Integrable (fun ω => ⨆ t : BlkIdx R, s * circleBlock H ρ w t ω) P ∧
      ∫ ω, (⨆ t : BlkIdx R, s * circleBlock H ρ w t ω) ∂P ≤ blkM R := by
  have hG : IsGaussianProcess (fun (t : BlkIdx R) ω => s * circleBlock H ρ w t ω) P := by
    simpa using (circleBlock_gaussian hh hH hρ w R).smul (fun _ => s)
  refine SupTail.integrable_iSup_of_continuous hG
    (fun ω => continuous_const.mul (circleBlock_cont hH hρ w R ω)) fun n t => ?_
  refine SupTail.integral_iSup_family_le hG (fun t => by
      rw [integral_const_mul, circleBlock_centered hh hH hρ w, mul_zero])
    (Nat.succ_pos n) t (blkPar (R := R)) (by norm_num)
    (fun i j => blkPar_diam R _ _) fun i j => ?_
  have e : (fun ω => (s * circleBlock H ρ w (t i) ω - s * circleBlock H ρ w (t j) ω) ^ 2) =
      fun ω => (circleBlock H ρ w (t i) ω - circleBlock H ρ w (t j) ω) ^ 2 := by
    funext ω
    rcases hs with rfl | rfl <;> ring
  rw [e]
  exact circleBlock_increments hh hH hρ w _ _

/-- Uniform Gaussian tails on every cell, including all radii in a factor-two
interval. The constants do not depend on the location or physical scale. -/
theorem circleBlock_tail (hh : IsWholePlaneGFF h P)
    (hH : IsCircleAvgVersion h P H) {ρ : ℝ} (hρ : 0 < ρ)
    (w : ℂ) (R : NNReal) {u : ℝ} (hu : 0 ≤ u) :
    P.real {ω | blkM R + u ≤ ⨆ t : BlkIdx R, |circleBlock H ρ w t ω|} ≤
      2 * Real.exp (-u ^ 2 / (2 * Real.sqrt (16 + 4 * R) ^ 2)) := by
  obtain ⟨i1, e1⟩ := circleBlock_esup hh hH hρ w R 1 (Or.inl rfl)
  obtain ⟨i2, e2⟩ := circleBlock_esup hh hH hρ w R (-1) (Or.inr rfl)
  simp only [one_mul, neg_one_mul] at i1 e1 i2 e2
  exact SupTail.tail_iSup_abs_le (circleBlock_gaussian hh hH hρ w R)
    (circleBlock_centered hh hH hρ w) (circleBlock_cont hH hρ w R)
    i1 i2 e1 e2 (circleBlock_variance hh hH hρ w) hu

end CriticalFK.P05
