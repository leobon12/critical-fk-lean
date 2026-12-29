import CriticalFK.P33Compare
import CriticalFK.P33Power

/-! Dominated convergence: the L¹ gaps of the characteristic functions vanish. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal BigOperators
namespace CriticalFK.P33

variable {w : ℤ → ℝ}

/-- Product domination of the two-coordinate characteristic powers. -/
lemma LogTail.box2_bound (h : LogTail w) {a : ℝ} (ha : 0 < a) :
    ∃ c : ℝ, 0 < c ∧ ∀ P : ℝ, 1 < P → ∀ n : ℕ, a ≤ duration P n → ∀ u : ℝ × ℝ,
      ‖box2 w P n u‖ ≤ major c u.1 * major c u.2 := by
  obtain ⟨c, hc, H⟩ := h.symb_decay
  refine ⟨c * a, by positivity, fun P hP n hn u => ?_⟩
  unfold box2
  by_cases hu : P⁻¹ • u ∈ torus ×ˢ torus
  · rw [indicator_of_mem hu]
    have e1 : (P⁻¹ • u).1 = u.1 / P := by simp [div_eq_inv_mul]
    have e2 : (P⁻¹ • u).2 = u.2 / P := by simp [div_eq_inv_mul]
    have h1 : |u.1 / P| ≤ Real.pi := by rw [← e1]; exact abs_le.2 hu.1
    have h2 : |u.2 / P| ≤ Real.pi := by rw [← e2]; exact abs_le.2 hu.2
    rw [e1, e2, norm_pow]
    have h3 : ‖symb w (u.1 / P) + symb w (u.2 / P)‖ ≤
        Real.exp (-(c * rate (u.1 / P)) + -(c * rate (u.2 / P))) := by
      refine (norm_add_le _ _).trans ?_
      have := Real.add_one_le_exp (-(c * rate (u.1 / P)) + -(c * rate (u.2 / P)))
      linarith [H _ h1, H _ h2]
    calc _ ≤ Real.exp (-(c * rate (u.1 / P)) + -(c * rate (u.2 / P))) ^ n := by gcongr
      _ = Real.exp (-(c * n * rate (u.1 / P))) * Real.exp (-(c * n * rate (u.2 / P))) := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
      _ ≤ _ := mul_le_mul (exp_rate_le_major hc ha hP hn h1) (exp_rate_le_major hc ha hP hn h2)
          (Real.exp_pos _).le (major_nonneg _ _)
  · rw [indicator_of_notMem hu, norm_zero]
    exact mul_nonneg (major_nonneg _ _) (major_nonneg _ _)

lemma LogTail.box1_bound (h : LogTail w) {a : ℝ} (ha : 0 < a) :
    ∃ c : ℝ, 0 < c ∧ ∀ P : ℝ, 1 < P → ∀ n : ℕ, a ≤ duration P n → ∀ u : ℝ,
      ‖box1 w P n u‖ ≤ major c u := by
  obtain ⟨c, hc, H⟩ := h.symb_decay
  refine ⟨2 * c * a, by positivity, fun P hP n hn u => ?_⟩
  unfold box1
  by_cases hu : P⁻¹ • u ∈ torus
  · rw [indicator_of_mem hu]
    have e1 : P⁻¹ • u = u / P := by simp [div_eq_inv_mul]
    have h1 : |u / P| ≤ Real.pi := by rw [← e1]; exact abs_le.2 hu
    rw [e1, norm_pow]
    have h3 : ‖2 * symb w (u / P)‖ ≤ Real.exp (-(2 * c * rate (u / P))) := by
      rw [norm_mul, Complex.norm_ofNat]
      have := Real.add_one_le_exp (-(2 * c * rate (u / P)))
      linarith [H _ h1]
    calc _ ≤ Real.exp (-(2 * c * rate (u / P))) ^ n := by gcongr
      _ = Real.exp (-(2 * c * n * rate (u / P))) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ _ := exp_rate_le_major (by positivity) ha hP hn h1
  · rw [indicator_of_notMem hu, norm_zero]
    exact major_nonneg _ _

lemma eventually_torus {ι : Type*} {l : Filter ι} {P : ι → ℝ} (hP : Tendsto P l atTop) (u : ℝ) :
    ∀ᶠ i in l, (P i)⁻¹ * u ∈ torus := by
  have : Tendsto (fun i => (P i)⁻¹ * u) l (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp hP).mul_const u
  exact this.eventually (Icc_mem_nhds (by linarith [Real.pi_pos]) Real.pi_pos)

lemma LogTail.symb_small (h : LogTail w) {ι : Type*} {l : Filter ι} {P : ι → ℝ}
    (hP : Tendsto P l atTop) (u : ℝ) : Tendsto (fun i => 1 / 2 - symb w (u / P i)) l (𝓝 0) := by
  have h1 : Tendsto (fun i => u / P i) l (𝓝 0) := hP.const_div_atTop u
  have h2 := (tendsto_const_nhds (x := (1 / 2 : ℂ))).sub ((h.continuous_symb.tendsto 0).comp h1)
  rw [h.symb_zero, sub_self] at h2
  exact h2

lemma tendsto_target {ι : Type*} {l : Filter ι} {t : ι → ℝ} {T : ℝ} (ht : Tendsto t l (𝓝 T)) (u : ℝ) :
    Tendsto (fun i => target (t i) u) l (𝓝 (target T u)) := by
  have : Continuous fun t : ℝ => target t u := by unfold target; fun_prop
  exact (this.tendsto T).comp ht

lemma norm_target_le {T t : ℝ} (ht : T / 2 ≤ t) (u : ℝ) : ‖target t u‖ ≤ ‖target (T / 2) u‖ := by
  rw [norm_target, norm_target]
  have := Real.pi_pos
  gcongr

theorem LogTail.gap2_tendsto (h : LogTail w) {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {P : ι → ℝ} {n : ι → ℕ} {t : ι → ℝ} {T : ℝ} (hT : 0 < T) (hP : Tendsto P l atTop)
    (hn : Tendsto (fun i => duration (P i) (n i)) l (𝓝 T)) (ht : Tendsto t l (𝓝 T)) :
    Tendsto (fun i => gap2 w (P i) (n i) (t i)) l (𝓝 0) := by
  obtain ⟨c, hc, H⟩ := h.box2_bound (half_pos hT)
  have h0 : (0 : ℝ) = ∫ _ : ℝ × ℝ, (0 : ℝ) := by simp
  rw [h0]
  unfold gap2
  refine tendsto_integral_filter_of_dominated_convergence
    (fun u : ℝ × ℝ => major c u.1 * major c u.2 + ‖target (T / 2) u.1‖ * ‖target (T / 2) u.2‖)
    ?_ ?_ ?_ ?_
  · refine Eventually.of_forall fun i => ?_
    exact ((measurable_box2 h.continuous_symb _ _).sub
      (((continuous_target _).comp continuous_fst).mul
        ((continuous_target _).comp continuous_snd)).measurable).norm.aestronglyMeasurable
  · filter_upwards [hP.eventually (eventually_gt_atTop 1),
      hn.eventually (lt_mem_nhds (by linarith : T / 2 < T)),
      ht.eventually (lt_mem_nhds (by linarith : T / 2 < T))] with i h1 h2 h3
    refine Eventually.of_forall fun u => ?_
    rw [norm_norm]
    refine (norm_sub_le _ _).trans (add_le_add (H _ h1 _ h2.le u) ?_)
    rw [norm_mul]
    exact mul_le_mul (norm_target_le h3.le _) (norm_target_le h3.le _) (norm_nonneg _) (norm_nonneg _)
  · exact ((integrable_major hc).mul_prod (integrable_major hc)).add
      ((integrable_target (half_pos hT)).norm.mul_prod (integrable_target (half_pos hT)).norm)
  · refine Eventually.of_forall fun u => ?_
    have h1 := (h.defect_scaled hP hn u.1).add (h.defect_scaled hP hn u.2)
    have h2 := pow_tendsto (l := l) (n := n)
      (x := fun i => (1 / 2 - symb w (u.1 / P i)) + (1 / 2 - symb w (u.2 / P i)))
      (by simpa using (h.symb_small hP u.1).add (h.symb_small hP u.2))
      (by simpa only [mul_add] using h1)
    have h3 : Tendsto (fun i => box2 w (P i) (n i) u) l (𝓝 (target T u.1 * target T u.2)) := by
      have e : target T u.1 * target T u.2 = Complex.exp (-(((Real.pi * T / 2 : ℝ) : ℂ) * |u.1| +
          ((Real.pi * T / 2 : ℝ) : ℂ) * |u.2|)) := by
        unfold target; rw [← Complex.exp_add]; congr 1; ring
      rw [e]
      refine h2.congr' ?_
      filter_upwards [eventually_torus hP u.1, eventually_torus hP u.2] with i h4 h5
      unfold box2
      rw [indicator_of_mem (show (P i)⁻¹ • u ∈ torus ×ˢ torus from ⟨h4, h5⟩)]
      congr 1
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, div_eq_inv_mul]
      ring
    have h4 := (h3.sub ((tendsto_target ht u.1).mul (tendsto_target ht u.2))).norm
    simpa using h4

theorem LogTail.gap1_tendsto (h : LogTail w) {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {P : ι → ℝ} {n : ι → ℕ} {t : ι → ℝ} {T : ℝ} (hT : 0 < T) (hP : Tendsto P l atTop)
    (hn : Tendsto (fun i => duration (P i) (n i)) l (𝓝 T)) (ht : Tendsto t l (𝓝 T)) :
    Tendsto (fun i => gap1 w (P i) (n i) (t i)) l (𝓝 0) := by
  obtain ⟨c, hc, H⟩ := h.box1_bound (half_pos hT)
  have h0 : (0 : ℝ) = ∫ _ : ℝ, (0 : ℝ) := by simp
  rw [h0]
  unfold gap1
  refine tendsto_integral_filter_of_dominated_convergence
    (fun u : ℝ => major c u + ‖target (T / 2) u‖) ?_ ?_ ?_ ?_
  · refine Eventually.of_forall fun i => ?_
    exact ((measurable_box1 h.continuous_symb _ _).sub
      (continuous_target _).measurable).norm.aestronglyMeasurable
  · filter_upwards [hP.eventually (eventually_gt_atTop 1),
      hn.eventually (lt_mem_nhds (by linarith : T / 2 < T)),
      ht.eventually (lt_mem_nhds (by linarith : T / 2 < T))] with i h1 h2 h3
    refine Eventually.of_forall fun u => ?_
    rw [norm_norm]
    exact (norm_sub_le _ _).trans (add_le_add (H _ h1 _ h2.le u) (norm_target_le (by linarith) _))
  · exact (integrable_major hc).add (integrable_target (half_pos hT)).norm
  · refine Eventually.of_forall fun u => ?_
    have h1 := (h.defect_scaled hP hn u).const_mul 2
    have h2 := pow_tendsto (l := l) (n := n) (x := fun i => 2 * (1 / 2 - symb w (u / P i)))
      (by simpa using (h.symb_small hP u).const_mul 2)
      (by refine h1.congr fun i => ?_; ring)
    have h3 : Tendsto (fun i => box1 w (P i) (n i) u) l (𝓝 (target (2 * T) u)) := by
      have e : target (2 * T) u = Complex.exp (-(2 * (((Real.pi * T / 2 : ℝ) : ℂ) * |u|))) := by
        unfold target; congr 1; push_cast; ring
      rw [e]
      refine h2.congr' ?_
      filter_upwards [eventually_torus hP u] with i h4
      unfold box1
      rw [indicator_of_mem (show (P i)⁻¹ • u ∈ torus from h4)]
      congr 1
      simp only [smul_eq_mul, div_eq_inv_mul]
      ring
    have h4 := (h3.sub (tendsto_target (ht.const_mul 2) u)).norm
    simpa using h4

end CriticalFK.P33
