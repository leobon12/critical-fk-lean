import CriticalFK.P1785Borel

/-! P593: "the jump of rank k of a path before time D has size x" is a Borel condition on (path, D, x).
Jumps larger than c are found by rational times: two times close to each other with values more than c apart. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical ENNReal NNReal
namespace CriticalFK.P593
open P1294 (RankedJump jumpSize)

variable (w : S12.SidePath)

theorem to_left (s : ℝ≥0) : Tendsto w (𝓝[<] s) (𝓝 (Function.leftLim (fun t => w t) s)) :=
  tendsto_leftLim_of_tendsto (w.cadlag.tendsto_nhdsLT s)

theorem to_right (s : ℝ≥0) : Tendsto w (𝓝[≥] s) (𝓝 (w s)) := P1785.right_cont w s

/-- Values near s, on both sides. -/
theorem both_sides (s : ℝ≥0) {ε : ℝ} (hε : 0 < ε) : ∃ a b : ℝ, a < s ∧ (s : ℝ) < b ∧
    (∀ q : ℝ≥0, a < q → q < s → ‖w q - Function.leftLim (fun t => w t) s‖ < ε) ∧
    ∀ q : ℝ≥0, s ≤ q → (q : ℝ) < b → ‖w q - w s‖ < ε := by
  have h1 := (to_left w s).eventually (Metric.ball_mem_nhds _ hε)
  have h2 := (to_right w s).eventually (Metric.ball_mem_nhds _ hε)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h1 h2
  obtain ⟨d1, p1, h1⟩ := h1
  obtain ⟨d2, p2, h2⟩ := h2
  refine ⟨s - d1, s + d2, by linarith, by linarith, fun q a b => ?_, fun q a b => ?_⟩
  · rw [← dist_eq_norm]
    refine h1 ?_ b
    have : (q : ℝ) < s := b
    rw [NNReal.dist_eq, abs_lt]; constructor <;> linarith
  · rw [← dist_eq_norm]
    refine h2 ?_ a
    have : (s : ℝ) ≤ q := a
    rw [NNReal.dist_eq, abs_lt]; constructor <;> linarith

theorem size_nonneg (s : ℝ≥0) : 0 ≤ jumpSize w s := norm_nonneg _

theorem left_close {s : ℝ≥0} {v : EuclideanSpace ℝ (Fin 2)} {ε a : ℝ} (hs : 0 < s) (ha : a < s)
    (h : ∀ q : ℝ≥0, a < q → q < s → ‖w q - v‖ < ε) : ‖Function.leftLim (fun t => w t) s - v‖ ≤ ε := by
  have : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hs⟩
  refine le_of_tendsto (((to_left w s).sub_const v).norm) ?_
  have h1 : ∀ᶠ q : ℝ≥0 in 𝓝[<] s, a < (q : ℝ) :=
    ((NNReal.continuous_coe.tendsto s).eventually (lt_mem_nhds ha)).filter_mono nhdsWithin_le_nhds
  filter_upwards [h1, self_mem_nhdsWithin] with q a b
  exact (h q a b).le

theorem size_zero : jumpSize w 0 = 0 := by
  have hb : (𝓝[<] (0 : ℝ≥0)) = ⊥ := by
    have : Iio (0 : ℝ≥0) = ∅ := by ext x; simp
    rw [this, nhdsWithin_empty]
  unfold jumpSize; rw [leftLim_eq_of_eq_bot _ hb, sub_self, norm_zero]

/-- Jumps near a time, but not at it, are small. -/
theorem small_near (x : ℝ≥0) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ s in 𝓝[≠] x, jumpSize w s ≤ 2 * ε := by
  obtain ⟨a, b, ha, hb, h1, h2⟩ := both_sides w x hε
  have e1 : ∀ᶠ s : ℝ≥0 in 𝓝[≠] x, a < (s : ℝ) := ((NNReal.continuous_coe.tendsto x).eventually (lt_mem_nhds ha)).filter_mono nhdsWithin_le_nhds
  have e2 : ∀ᶠ s : ℝ≥0 in 𝓝[≠] x, (s : ℝ) < b := ((NNReal.continuous_coe.tendsto x).eventually (gt_mem_nhds hb)).filter_mono nhdsWithin_le_nhds
  filter_upwards [e1, e2, self_mem_nhdsWithin] with s s1 s2 s3
  have tri : ∀ v : EuclideanSpace ℝ (Fin 2), ‖w s - v‖ < ε → ‖Function.leftLim (fun t => w t) s - v‖ ≤ ε → jumpSize w s ≤ 2 * ε := by
    intro v k1 k2
    have := norm_sub_le (w s - v) (Function.leftLim (fun t => w t) s - v)
    rw [sub_sub_sub_cancel_right] at this
    unfold jumpSize; linarith
  rcases lt_or_gt_of_ne (show s ≠ x from s3) with hs | hs
  · rcases eq_or_ne s 0 with rfl | h0
    · rw [size_zero]; linarith
    · exact tri _ (h1 s s1 hs) (left_close w (pos_iff_ne_zero.2 h0) s1 fun q q1 q2 => h1 q q1 (q2.trans hs))
  · exact tri _ (h2 s hs.le s2) (left_close w (zero_le.trans_lt hs) (show (x : ℝ) < s from hs) fun q q1 q2 =>
      h2 q (show (x : ℝ) < q from q1).le ((show (q : ℝ) < s from q2).trans s2))

theorem finite_big (T : ℝ≥0) {c : ℝ} (hc : 0 < c) : {s : ℝ≥0 | s ≤ T ∧ c < jumpSize w s}.Finite := by
  by_contra h
  obtain ⟨x, -, hx⟩ := Set.Infinite.exists_accPt_of_subset_isCompact (K := Icc 0 T) h isCompact_Icc fun s hs => ⟨zero_le, hs.1⟩
  have h1 := (accPt_iff_frequently_nhdsNE.1 hx).and_eventually (small_near w x (half_pos hc))
  obtain ⟨s, h2, h3⟩ := h1.exists
  linarith [h2.2]

/-- Rational times near each other in [a,b] with values at least c apart. -/
def Leap (a b : ℚ) (c : ℝ) : Prop := ∀ n : ℕ, ∃ p q : ℚ, a ≤ p ∧ p < q ∧ q ≤ b ∧ (q : ℝ) - p < 1 / ((n : ℝ) + 1) ∧
  c ≤ ‖w (Real.toNNReal q) - w (Real.toNNReal p)‖

theorem jump_of_leap {a b : ℚ} (ha : 0 ≤ a) {c : ℝ} (h : Leap w a b c) :
    ∃ s : ℝ≥0, (a : ℝ) ≤ s ∧ (s : ℝ) ≤ b ∧ c ≤ jumpSize w s := by
  choose p q h1 h2 h3 h4 h5 using h
  have hp : ∀ n, (Real.toNNReal (p n) : ℝ) = p n := fun n => Real.coe_toNNReal _ (by exact_mod_cast ha.trans (h1 n))
  have hq : ∀ n, (Real.toNNReal (q n) : ℝ) = q n := fun n => Real.coe_toNNReal _ (by exact_mod_cast (ha.trans (h1 n)).trans (h2 n).le)
  obtain ⟨x, hx, φ, hφ, hl⟩ := isCompact_Icc.tendsto_subseq (x := fun n => (p n : ℝ)) (s := Icc (a : ℝ) b)
    fun n => ⟨by exact_mod_cast h1 n, by exact_mod_cast (h2 n).le.trans (h3 n)⟩
  have hx0 : 0 ≤ x := le_trans (by exact_mod_cast ha) hx.1
  have hl' : Tendsto (fun n => (q (φ n) : ℝ)) atTop (𝓝 x) := by
    have h0 : Tendsto (fun n => 1 / (((φ n : ℕ) : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl (by have := hl.add h0; rwa [add_zero] at this) (fun n => ?_) fun n => ?_
    · exact (show (p (φ n) : ℝ) < q (φ n) by exact_mod_cast h2 _).le
    · have := h4 (φ n); change (q (φ n) : ℝ) ≤ p (φ n) + 1 / (((φ n : ℕ) : ℝ) + 1); linarith
  refine ⟨⟨x, hx0⟩, hx.1, hx.2, le_of_forall_pos_le_add fun ε hε => ?_⟩
  obtain ⟨a', b', a1, b1, g1, g2⟩ := both_sides w ⟨x, hx0⟩ (half_pos hε)
  obtain ⟨n, n1, n2, n3, n4⟩ := ((hl.eventually (lt_mem_nhds a1)).and ((hl.eventually (gt_mem_nhds b1)).and
    ((hl'.eventually (lt_mem_nhds a1)).and (hl'.eventually (gt_mem_nhds b1))))).exists
  simp only [Function.comp] at n1 n2 n3 n4
  have hpq : Real.toNNReal (p (φ n)) < Real.toNNReal (q (φ n)) := by
    rw [← NNReal.coe_lt_coe, hp, hq]; exact_mod_cast h2 _
  have h6 := h5 (φ n)
  set P := Real.toNNReal (p (φ n))
  set Q := Real.toNNReal (q (φ n))
  set y : ℝ≥0 := ⟨x, hx0⟩
  rw [← hp] at n1 n2
  rw [← hq] at n3 n4
  have hj := size_nonneg w y
  rcases lt_or_ge Q y with hQ | hQ
  · have k1 := g1 Q n3 hQ
    have k2 := g1 P n1 (hpq.trans hQ)
    have := norm_sub_le (w Q - Function.leftLim (fun t => w t) y) (w P - Function.leftLim (fun t => w t) y)
    rw [sub_sub_sub_cancel_right] at this
    linarith
  · have k1 := g2 Q hQ n4
    rcases lt_or_ge P y with hP | hP
    · have k2 := g1 P n1 hP
      have e : w Q - w P = (w Q - w y) + (w y - Function.leftLim (fun t => w t) y) - (w P - Function.leftLim (fun t => w t) y) := by abel
      have t1 := norm_sub_le ((w Q - w y) + (w y - Function.leftLim (fun t => w t) y)) (w P - Function.leftLim (fun t => w t) y)
      have t2 := norm_add_le (w Q - w y) (w y - Function.leftLim (fun t => w t) y)
      rw [← e] at t1
      change c ≤ ‖w y - Function.leftLim (fun t => w t) y‖ + ε
      linarith
    · have k2 := g2 P hP n2
      have := norm_sub_le (w Q - w y) (w P - w y)
      rw [sub_sub_sub_cancel_right] at this
      linarith

theorem leap_of_jump {s : ℝ≥0} {a b : ℚ} (ha : 0 ≤ a) (h1 : (a : ℝ) < s) (h2 : (s : ℝ) < b) {c : ℝ} (h : c < jumpSize w s) :
    Leap w a b c := by
  intro n
  obtain ⟨a', b', a1, b1, g1, g2⟩ := both_sides w s (half_pos (sub_pos.2 h))
  have hn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  obtain ⟨p, p1, p2⟩ := exists_rat_btwn (show max (max a' a) ((s : ℝ) - 1 / ((n : ℝ) + 1) / 2) < s from max_lt (max_lt a1 h1) (by linarith))
  obtain ⟨q, q1, q2⟩ := exists_rat_btwn (show (s : ℝ) < min (min b' b) ((s : ℝ) + 1 / ((n : ℝ) + 1) / 2) from lt_min (lt_min b1 h2) (by linarith))
  have p3 := (le_max_left _ _).trans_lt p1
  have p4 := (le_max_right _ _).trans_lt p1
  have q3 := q2.trans_le (min_le_left _ _)
  have q4 := q2.trans_le (min_le_right _ _)
  have p5 : (a : ℝ) < p := (le_max_right _ _).trans_lt p3
  have p0 : (0 : ℝ) ≤ p := (show (0 : ℝ) ≤ a by exact_mod_cast ha).trans p5.le
  have q0 : (0 : ℝ) ≤ q := s.2.trans q1.le
  refine ⟨p, q, by exact_mod_cast p5.le, by exact_mod_cast p2.trans q1, by exact_mod_cast (q3.trans_le (min_le_right _ _)).le, by linarith, ?_⟩
  have k1 := g1 (Real.toNNReal p) (by rw [Real.coe_toNNReal _ p0]; exact (le_max_left _ _).trans_lt p3)
    (by rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ p0]; exact p2)
  have k2 := g2 (Real.toNNReal q) (by rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ q0]; exact q1.le)
    (by rw [Real.coe_toNNReal _ q0]; exact q3.trans_le (min_le_left _ _))
  set P := Real.toNNReal (p : ℝ)
  set Q := Real.toNNReal (q : ℝ)
  have e : w s - Function.leftLim (fun t => w t) s = (w Q - w P) - (w Q - w s) + (w P - Function.leftLim (fun t => w t) s) := by abel
  have t1 := norm_add_le ((w Q - w P) - (w Q - w s)) (w P - Function.leftLim (fun t => w t) s)
  have t2 := norm_sub_le (w Q - w P) (w Q - w s)
  rw [← e] at t1
  have : jumpSize w s = ‖w s - Function.leftLim (fun t => w t) s‖ := rfl
  linarith

theorem measurable_leap (a b : ℚ) (c : ℚ) : MeasurableSet {w : S12.SidePath | Leap w a b c} := by
  unfold Leap
  simp only [ofPred_forall, ofPred_exists]
  refine .iInter fun n => .iUnion fun p => .iUnion fun q => ?_
  refine .inter (.const _) (.inter (.const _) (.inter (.const _) (.inter (.const _) ?_)))
  exact measurableSet_le measurable_const ((GMCTilings.CadlagPath.measurable_eval _).sub (GMCTilings.CadlagPath.measurable_eval _)).norm

end CriticalFK.P593
