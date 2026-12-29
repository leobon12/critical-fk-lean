import CriticalFK.P142Clock
import CriticalFK.P142BigJumps

/-! A height which obeys the completed-graph equations of a càdlàg function
is continuous on the expanded interval. -/
noncomputable section
open Set Filter Topology
open scoped NNReal Classical
namespace CriticalFK.P142

variable {w : ℕ → ℝ} {s : ℕ → ℝ≥0} {f : ℝ≥0 → ℝ} {H : ℝ → ℝ} {T : ℝ≥0}

/-- The completed-graph equations up to the time `T`. -/
def Completed (w : ℕ → ℝ) (s : ℕ → ℝ≥0) (f : ℝ≥0 → ℝ) (T : ℝ≥0) (H : ℝ → ℝ) : Prop :=
  ∀ t ≤ T, ∀ r ∈ Icc (0 : ℝ) 1,
    H ((1 - r) * B w s t + r * A w s t) = (1 - r) * Function.leftLim f t + r * f t

lemma Completed.at_B (h : Completed w s f T H) {t : ℝ≥0} (ht : t ≤ T) :
    H (B w s t) = Function.leftLim f t := by simpa using h t ht 0 (by simp)

lemma Completed.at_A (h : Completed w s f T H) {t : ℝ≥0} (ht : t ≤ T) :
    H (A w s t) = f t := by simpa using h t ht 1 (by simp)

lemma leftLim_ball (hf : IsCadlag f) {a b t : ℝ≥0} {l ε : ℝ}
    (h : ∀ r ∈ Ioo a b, |f r - l| ≤ ε) (ht : t ∈ Ioo a b) : |Function.leftLim f t - l| ≤ ε := by
  have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨a, ht.1⟩
  refine le_of_tendsto ((hf.tendsto_nhdsLT_leftLim t).sub_const l).abs ?_
  filter_upwards [Ioo_mem_nhdsLT ht.1] with r hr
  exact h r ⟨hr.1, hr.2.trans ht.2⟩

lemma convex_ball {x y l ε r : ℝ} (hx : |x - l| ≤ ε) (hy : |y - l| ≤ ε) (hr : r ∈ Icc (0 : ℝ) 1) :
    |(1 - r) * x + r * y - l| ≤ ε := by
  rw [abs_le] at *
  constructor <;> nlinarith [mul_nonneg hr.1 (sub_nonneg.2 hy.1), mul_nonneg hr.1 (sub_nonneg.2 hy.2),
    mul_nonneg (sub_nonneg.2 hr.2) (sub_nonneg.2 hx.1), mul_nonneg (sub_nonneg.2 hr.2) (sub_nonneg.2 hx.2)]

/-- The value at any clock reading is on the vertical segment of its time. -/
lemma Completed.param (h : Completed w s f T H) (h0 : ∀ n, 0 ≤ w n) (hs : Summable w) {u : ℝ}
    (hu : u ∈ Icc 1 (B w s T)) : ∃ t ≤ T, B w s t ≤ u ∧ u ≤ A w s t ∧ ∃ r ∈ Icc (0 : ℝ) 1,
      u = (1 - r) * B w s t + r * A w s t ∧ H u = (1 - r) * Function.leftLim f t + r * f t := by
  obtain ⟨t, ht, h1, h2⟩ := exists_param h0 hs hu.1 hu.2
  obtain ⟨r, hr, he⟩ := exists_ratio h1 h2
  exact ⟨t, ht, h1, h2, r, hr, he, by rw [he]; exact h t ht r hr⟩

lemma Completed.on_jump (h : Completed w s f T H) {t : ℝ≥0} (ht : t ≤ T) :
    ContinuousOn H (Icc (B w s t) (A w s t)) := by
  rcases le_or_gt (A w s t) (B w s t) with hc | hc
  · exact (subsingleton_Icc_of_ge hc).continuousOn _
  · refine ContinuousOn.congr (f := fun u => (1 - (u - B w s t) / (A w s t - B w s t)) * Function.leftLim f t +
      (u - B w s t) / (A w s t - B w s t) * f t) (by fun_prop) fun u hu => ?_
    have hp : 0 < A w s t - B w s t := sub_pos.2 hc
    dsimp only
    rw [← h t ht _ ⟨div_nonneg (sub_nonneg.2 hu.1) hp.le, (div_le_one hp).2 (by linarith [hu.2])⟩]
    congr 1
    field_simp
    ring

lemma Completed.right (h : Completed w s f T H) (h0 : ∀ n, 0 ≤ w n) (hs : Summable w)
    (hf : IsCadlag f) {t : ℝ≥0} (ht : t ≤ T) :
    ContinuousWithinAt H (Icc (A w s t) (B w s T)) (A w s t) := by
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have h1 := (hf.isRightContinuous t).tendsto.eventually (Metric.closedBall_mem_nhds (f t) (half_pos hε))
  obtain ⟨b, hb, hb'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h1
  have hball : ∀ r ∈ Ioo t b, |f r - f t| ≤ ε / 2 := fun r hr => hb' hr
  have hbt : (t : ℝ) < b := hb
  refine ⟨b - t, by linarith, fun {u} hu hd => ?_⟩
  rw [h.at_A ht, Real.dist_eq]
  rcases hu.1.eq_or_lt with he | hlt
  · rw [← he, h.at_A ht]; simpa using hε
  have hu1 : 1 ≤ u := by
    have := one_add_le_A (s := s) h0 t
    have := t.coe_nonneg
    linarith
  obtain ⟨q, hq, h2, h3, r, hr, -, h4⟩ := h.param h0 hs ⟨hu1, hu.2⟩
  have hd' : u < A w s t + (b - t) := by
    rw [Real.dist_eq, abs_lt] at hd; linarith [hd.2]
  have hqt : t < q := (A_strictMono (s := s) h0 hs).lt_iff_lt.1 (hlt.trans_le h3)
  have hqb : q < b := by
    by_contra hc
    have h5 := A_add_le_B (s := s) h0 hs hb
    rcases (not_lt.1 hc).eq_or_lt with e | e
    · subst e; linarith
    · linarith [A_lt_B (s := s) h0 hs e, B_le_A (s := s) h0 hs b]
  rw [h4]
  linarith [convex_ball (leftLim_ball hf hball ⟨hqt, hqb⟩) (hball q ⟨hqt, hqb⟩) hr]

lemma Completed.left (h : Completed w s f T H) (h0 : ∀ n, 0 ≤ w n) (hs : Summable w)
    (hf : IsCadlag f) {t : ℝ≥0} (ht : t ≤ T) :
    ContinuousWithinAt H (Icc 1 (B w s t)) (B w s t) := by
  rcases eq_or_ne t 0 with rfl | htz
  · rw [B_zero, Icc_self]; exact continuousWithinAt_singleton
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have h1 := (hf.tendsto_nhdsLT_leftLim t).eventually
    (Metric.closedBall_mem_nhds (Function.leftLim f t) (half_pos hε))
  obtain ⟨b, hb, hb'⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' (pos_iff_ne_zero.2 htz)).1 h1
  have hball : ∀ r ∈ Ioo b t, |f r - Function.leftLim f t| ≤ ε / 2 := fun r hr => hb' hr
  have hbt : (b : ℝ) < t := hb
  refine ⟨t - b, by linarith, fun {u} hu hd => ?_⟩
  rw [h.at_B ht, Real.dist_eq]
  rcases hu.2.eq_or_lt with he | hlt
  · rw [he, h.at_B ht]; simpa using hε
  have hBT : B w s t ≤ B w s T := by
    rcases ht.eq_or_lt with e | e
    · rw [e]
    · linarith [A_lt_B (s := s) h0 hs e, B_le_A (s := s) h0 hs t]
  obtain ⟨q, hq, h2, h3, r, hr, -, h4⟩ := h.param h0 hs ⟨hu.1, hu.2.trans hBT⟩
  have hd' : B w s t - (t - b) < u := by
    rw [Real.dist_eq, abs_lt] at hd; linarith [hd.1]
  have hqt : q < t := by
    by_contra hc
    rcases (not_lt.1 hc).eq_or_lt with e | e
    · subst e; linarith
    · linarith [A_lt_B (s := s) h0 hs e, B_le_A (s := s) h0 hs t]
  have hqb : b < q := by
    by_contra hc
    have h5 := A_add_le_B (s := s) h0 hs hb
    linarith [(A_strictMono (s := s) h0 hs).monotone (not_lt.1 hc)]
  rw [h4]
  linarith [convex_ball (leftLim_ball hf hball ⟨hqb, hqt⟩) (hball q ⟨hqb, hqt⟩) hr]

theorem Completed.continuousOn (h : Completed w s f T H) (h0 : ∀ n, 0 ≤ w n) (hs : Summable w)
    (hf : IsCadlag f) : ContinuousOn H (Icc 1 (B w s T)) := by
  intro u hu
  obtain ⟨t, ht, h1, h2⟩ := exists_param h0 hs hu.1 hu.2
  have c1 : ContinuousWithinAt H (Icc 1 (B w s t)) u := by
    rcases h1.eq_or_lt with e | e
    · rw [← e]; exact h.left h0 hs hf ht
    · exact continuousWithinAt_of_notMem_closure (by rw [closure_Icc]; exact fun hc => absurd hc.2 (not_le.2 e))
  have c3 : ContinuousWithinAt H (Icc (A w s t) (B w s T)) u := by
    rcases h2.eq_or_lt with e | e
    · rw [e]; exact h.right h0 hs hf ht
    · exact continuousWithinAt_of_notMem_closure (by rw [closure_Icc]; exact fun hc => absurd hc.1 (not_le.2 e))
  refine ((c1.union (h.on_jump ht u ⟨h1, h2⟩)).union c3).mono fun x hx => ?_
  rcases le_total x (B w s t) with a | a
  · exact .inl (.inl ⟨hx.1, a⟩)
  · rcases le_total x (A w s t) with b | b
    · exact .inl (.inr ⟨a, b⟩)
    · exact .inr ⟨b, hx.2⟩

end CriticalFK.P142
