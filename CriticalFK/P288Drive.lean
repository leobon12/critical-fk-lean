import CriticalFK.P288Good
import CriticalFK.P288Conv

/-! P288, 18: if the Brownian motions converge, so do the drivers and the gaps. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory TopologicalSpace
open scoped NNReal ENNReal

namespace CriticalFK.P288

open IGBlueprint IGBlueprint.Lib Geo

variable {ρ : ℝ} {f : Sm}

/-- The two gaps in real time. -/
def gR (f : Sm) (s : Side) (u : ℝ) : ℝ := gap (sg f) s u.toNNReal

theorem Ok.two_gap (h : Ok ρ f) (s : Side) {t : ℝ} (ht : 0 ≤ t) : (∫ u in (0 : ℝ)..t, 2 / gR f s u) = s.sign * (sg f).V s 0 t.toNNReal := by
  have h1 := int_gap h.eqs s 2 t.toNNReal
  rw [Real.coe_toNNReal t ht] at h1
  unfold gR
  rw [h1]; ring

theorem Ok.gaps (h : Ok ρ f) : Gaps (gR f .right) (gR f .left) := by
  have hc : ∀ s, Continuous (gR f s) := fun s => (cont_gap f s).comp continuous_real_toNNReal
  have hi : ∀ s t, 0 ≤ t → IntervalIntegrable (fun u => 2 / gR f s u) volume 0 t := fun s t ht => by
    refine ((h.eqs.int s t ht).const_mul s.sign).congr fun u _ => ?_
    have hσ := sign_sq s
    have hσ0 : s.sign ≠ 0 := fun e => by simpa [e] using hσ
    show s.sign * (2 / ((sg f).V s 0 u.toNNReal - (sg f).W u.toNNReal)) = 2 / (s.sign * ((sg f).V s 0 u.toNNReal - (sg f).W u.toNNReal))
    by_cases h0 : (sg f).V s 0 u.toNNReal - (sg f).W u.toNNReal = 0
    · simp [h0]
    · field_simp
      linear_combination hσ
  have hp : ∀ s, ∀ᵐ u ∂volume.restrict (Ici (0 : ℝ)), 0 < gR f s u := fun s => by
    rw [← restrict_Ioi_eq_restrict_Ici]
    filter_upwards [ae_restrict_of_ae (h.pos s), ae_restrict_mem measurableSet_Ioi] with u hu hu0
    exact hu hu0
  refine ⟨hc _, hc _, fun t => h.eqs.sgn _ _, fun t => h.eqs.sgn _ _, hi _, hi _, hp _, hp _, fun t ht => ?_⟩
  rw [h.two_gap _ ht, h.two_gap _ ht]
  simp only [gR, gap, Side.sign]; ring

theorem Ok.forced {k : ℝ} (h : Ok ρ f) (hk : 0 < k) (hρ : ρ = (k - 6) / 2) :
    Forced (k - 4) (fun t => 2 * Real.sqrt k * bb k ρ f t.toNNReal) (gR f .right) (gR f .left) := fun t ht => by
  have e : ∀ s, (∫ u in (0 : ℝ)..t, 1 / gR f s u) = s.sign * (sg f).V s 0 t.toNNReal / 2 := fun s => by
    rw [← h.two_gap s ht, ← intervalIntegral.integral_div]
    congr 1; funext u; ring
  have hs : Real.sqrt k ≠ 0 := (Real.sqrt_pos.2 hk).ne'
  have e2 : Real.sqrt k * bb k ρ f t.toNNReal = (sg f).W t.toNNReal + ρ / 2 * ((sg f).V .left 0 t.toNNReal + (sg f).V .right 0 t.toNNReal) := by
    show Real.sqrt k * (_ / Real.sqrt k) = _
    rw [mul_div_cancel₀ _ hs]
  show gR f .left t - gR f .right t = 2 * Real.sqrt k * bb k ρ f t.toNNReal + _
  rw [e, e, mul_assoc 2, e2, hρ]
  simp only [gR, gap, Side.sign]; ring

variable {kn : ℕ → ℝ} {fn : ℕ → Sm}

/-- **The gaps converge uniformly on compact sets.** -/
theorem gap_unif (hk : ∀ n, 3 < kn n ∧ kn n ≤ 4) (hkl : Tendsto kn atTop (𝓝 4)) (hn : ∀ n, Ok ((kn n - 6) / 2) (fn n)) (h : Ok ((4 - 6) / 2) f)
    (hb : Tendsto (fun n => bb (kn n) ((kn n - 6) / 2) (fn n)) atTop (𝓝 (bb 4 ((4 - 6) / 2) f))) (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ s ∈ Icc (0 : ℝ) T, |gR (fn n) .right s - gR f .right s| ≤ ε ∧ |gR (fn n) .left s - gR f .left s| ≤ ε := by
  set S := gR f .right T + gR f .left T
  have hS : 0 ≤ S := add_nonneg (h.eqs.sgn _ _) (h.eqs.sgn _ _)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_bound_of_continuousOn (bb 4 ((4 - 6) / 2) f).continuous.continuousOn
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 ⟨le_rfl, zero_le⟩)
  have hsq : Tendsto (fun n => Real.sqrt (kn n)) atTop (𝓝 (Real.sqrt 4)) := (Real.continuous_sqrt.tendsto 4).comp hkl
  have h1 : ∀ᶠ n in atTop, ∀ x ∈ Icc (0 : ℝ≥0) T, |bb (kn n) ((kn n - 6) / 2) (fn n) x - bb 4 ((4 - 6) / 2) f x| ≤ ε / 32 := by
    have h2 := (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.1 hb) _ (isCompact_Icc (a := (0 : ℝ≥0)) (b := T))
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 h2 (ε / 32) (by positivity)] with n h3 x hx
    have := (h3 x hx).le
    rwa [dist_comm, Real.dist_eq] at this
  have h2 : ∀ᶠ n in atTop, |Real.sqrt (kn n) - Real.sqrt 4| * C ≤ ε / 32 := by
    have h3 : Tendsto (fun n => |Real.sqrt (kn n) - Real.sqrt 4| * C) atTop (𝓝 0) := by
      have := ((hsq.sub_const (Real.sqrt 4)).abs).mul_const C
      simpa using this
    exact (h3.eventually (gt_mem_nhds (by positivity))).mono fun _ h => h.le
  have h3 : ∀ᶠ n in atTop, |kn n - 4| * S ≤ ε / 2 := by
    have h3 : Tendsto (fun n => |kn n - 4| * S) atTop (𝓝 0) := by
      have := ((hkl.sub_const 4).abs).mul_const S
      simpa using this
    exact (h3.eventually (gt_mem_nhds (by positivity))).mono fun _ h => h.le
  filter_upwards [h1, h2, h3] with n a1 a2 a3 s hs
  have F := (hn n).forced (by linarith [(hk n).1]) rfl
  have F' : Forced 0 (fun t => 2 * Real.sqrt 4 * bb 4 ((4 - 6) / 2) f t.toNNReal) (gR f .right) (gR f .left) := by
    have := h.forced (k := 4) (by norm_num) rfl
    rwa [sub_self] at this
  have hc : |kn n - 4| ≤ 1 := by rw [abs_le]; constructor <;> linarith [(hk n).1, (hk n).2]
  have s4 : Real.sqrt (kn n) ≤ 2 := by
    rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (hk n).2
  have hst := stab (hn n).gaps h.gaps hc F F' (T := T) (e := ε / 4) T.2 (fun x hx => ?_) s hs
  · have a3' : |kn n - 4| * (gR f .right T + gR f .left T) ≤ ε / 2 := a3
    exact ⟨hst.1.trans (by linarith), hst.2.trans (by linarith)⟩
  · have hx' : x.toNNReal ∈ Icc (0 : ℝ≥0) T := ⟨zero_le, Real.toNNReal_le_iff_le_coe.2 hx.2⟩
    have b1 := a1 _ hx'
    have b2 := hC _ hx'
    rw [Real.norm_eq_abs] at b2
    set y := bb (kn n) ((kn n - 6) / 2) (fn n) x.toNNReal
    set y' := bb 4 ((4 - 6) / 2) f x.toNNReal
    have e : 2 * Real.sqrt (kn n) * y - 2 * Real.sqrt 4 * y' = 2 * (Real.sqrt (kn n) * (y - y') + (Real.sqrt (kn n) - Real.sqrt 4) * y') := by ring
    show |2 * Real.sqrt (kn n) * y - 2 * Real.sqrt 4 * y'| ≤ _
    rw [e, abs_mul, abs_two]
    have c1 : |Real.sqrt (kn n) * (y - y')| ≤ 2 * (ε / 32) := by
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_mul s4 b1 (abs_nonneg _) (by norm_num)
    have c2 : |(Real.sqrt (kn n) - Real.sqrt 4) * y'| ≤ ε / 32 := by
      rw [abs_mul]; exact (mul_le_mul_of_nonneg_left b2 (abs_nonneg _)).trans a2
    exact (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add c1 c2)) zero_le_two).trans (by linarith)

theorem gap_lim (hk : ∀ n, 3 < kn n ∧ kn n ≤ 4) (hkl : Tendsto kn atTop (𝓝 4)) (hn : ∀ n, Ok ((kn n - 6) / 2) (fn n)) (h : Ok ((4 - 6) / 2) f)
    (hb : Tendsto (fun n => bb (kn n) ((kn n - 6) / 2) (fn n)) atTop (𝓝 (bb 4 ((4 - 6) / 2) f))) (σ : Side) (t : ℝ≥0) :
    Tendsto (fun n => gap (sg (fn n)) σ t) atTop (𝓝 (gap (sg f) σ t)) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [gap_unif hk hkl hn h hb t (half_pos hε)] with n h1
  have h2 := h1 t ⟨t.2, le_rfl⟩
  simp only [gR, Real.toNNReal_coe] at h2
  rw [Real.dist_eq]
  cases σ
  · linarith [h2.2]
  · linarith [h2.1]

/-- **The drivers converge uniformly on compact sets.** -/
theorem W_unif (hk : ∀ n, 3 < kn n ∧ kn n ≤ 4) (hkl : Tendsto kn atTop (𝓝 4)) (hn : ∀ n, Ok ((kn n - 6) / 2) (fn n)) (h : Ok ((4 - 6) / 2) f)
    (hb : Tendsto (fun n => bb (kn n) ((kn n - 6) / 2) (fn n)) atTop (𝓝 (bb 4 ((4 - 6) / 2) f))) (T : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ s ∈ Icc (0 : ℝ) T, |drv (sg (fn n)) s - drv (sg f) s| ≤ ε := by
  have h1 := gap_unif hk hkl hn h hb T (half_pos hε)
  have h2 := recip_lim (p := gR f .right) (q := gR f .left) (pn := fun n => gR (fn n) .right) (qn := fun n => gR (fn n) .left) h.gaps (fun n => (hn n).gaps) (T := T) T.2
    (fun s hs => (gap_lim hk hkl hn h hb _ _)) (fun s hs => (gap_lim hk hkl hn h hb _ _))
  filter_upwards [h1, h2.eventually (gt_mem_nhds (half_pos hε))] with n a1 a2 s hs
  have m1 := mark_lim (T := T) ((hn n).gaps.ip T T.2) (h.gaps.ip T T.2) hs
  rw [(hn n).two_gap _ hs.1, h.two_gap _ hs.1] at m1
  have m2 : 0 ≤ ∫ s in (0 : ℝ)..T, |2 / gR (fn n) .left s - 2 / gR f .left s| := intervalIntegral.integral_nonneg T.2 fun _ _ => abs_nonneg _
  have m3 := (a1 s hs).1
  simp only [gR, gap, Side.sign, one_mul] at m1 m3
  show |(sg (fn n)).W s.toNNReal - (sg f).W s.toNNReal| ≤ ε
  have e : (sg (fn n)).W s.toNNReal - (sg f).W s.toNNReal = ((sg (fn n)).V .right 0 s.toNNReal - (sg f).V .right 0 s.toNNReal) -
    (((sg (fn n)).V .right 0 s.toNNReal - (sg (fn n)).W s.toNNReal) - ((sg f).V .right 0 s.toNNReal - (sg f).W s.toNNReal)) := by ring
  rw [e]
  simp only [gR, gap, Side.sign, one_mul] at a2 m2
  refine (abs_sub _ _).trans ?_
  linarith

end CriticalFK.P288
