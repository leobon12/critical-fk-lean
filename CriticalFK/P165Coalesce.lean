import CriticalFK.P165Walk

/-! Deterministic coalescing: a label of vanishing height is not separated from the
target before the lifetime of the limiting path, so both routes have the same limit. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace CriticalFK.P165
open S08 F14

/-- The path stays away from zero on compact intervals before its lifetime. -/
def AwayFromZero (v : S07.CornerPath) (a : S07.Side) : Prop :=
  ∀ T : ℝ≥0, (T : ℝ≥0∞) < v.1 → ∃ δ > (0 : ℝ), ∀ t ≤ T, δ ≤ S07.sidePath v a t

lemma cadlag_side (v : S07.CornerPath) (a : S07.Side) : IsCadlag (S07.sidePath v a) := by
  cases a
  · exact v.2.property.continuous_comp continuous_fst
  · exact v.2.property.continuous_comp continuous_snd

/-- A càdlàg function with positive values and positive left limits is bounded below. -/
lemma cadlag_lower {f : ℝ≥0 → ℝ} (hf : IsCadlag f) {T : ℝ≥0} (h1 : ∀ t ≤ T, 0 < f t)
    (h2 : ∀ t ≤ T, 0 < t → 0 < Function.leftLim f t) : ∃ δ > (0 : ℝ), ∀ t ≤ T, δ ≤ f t := by
  have hloc : ∀ x ∈ Icc 0 T, ∃ u ∈ 𝓝[Icc 0 T] x, ∃ δ > (0 : ℝ), ∀ t ∈ u, δ ≤ f t := by
    intro x hx
    have hr : ∀ᶠ t in 𝓝[>] x, f x / 2 < f t :=
      (hf.isRightContinuous x).eventually_const_lt (by linarith [h1 x hx.2])
    have hl : ∃ d > (0 : ℝ), ∀ᶠ t in 𝓝[<] x, d < f t := by
      rcases eq_or_ne x 0 with rfl | h0
      · refine ⟨1, one_pos, ?_⟩
        have : Iio (0 : ℝ≥0) = ∅ := by ext; simp
        rw [this, nhdsWithin_empty]; exact eventually_bot
      · have hp := h2 x hx.2 (pos_iff_ne_zero.2 h0)
        exact ⟨_, half_pos hp, (hf.tendsto_nhdsLT_leftLim x).eventually_const_lt (by linarith)⟩
    obtain ⟨d, hd, hl⟩ := hl
    have hx0 := h1 x hx.2
    refine ⟨{t | min d (f x / 2) ≤ f t}, mem_nhdsWithin_of_mem_nhds ?_, _,
      lt_min hd (half_pos hx0), fun t ht => ht⟩
    rw [← nhdsNE_sup_pure, ← nhdsLT_sup_nhdsGT]
    refine mem_sup.2 ⟨mem_sup.2 ⟨?_, ?_⟩, ?_⟩
    · exact hl.mono fun t ht => (min_le_left _ _).trans ht.le
    · exact hr.mono fun t ht => (min_le_right _ _).trans ht.le
    · exact mem_pure.2 ((min_le_right _ _).trans (show f x / 2 ≤ f x by linarith))
  obtain ⟨δ, hδ, h⟩ := isCompact_Icc.induction_on
    (p := fun s : Set ℝ≥0 => ∃ δ > (0 : ℝ), ∀ t ∈ s, δ ≤ f t) ⟨1, one_pos, by simp⟩
    (fun s t hst ⟨δ, hδ, h⟩ => ⟨δ, hδ, fun x hx => h x (hst hx)⟩)
    (fun s t ⟨δ, hδ, h⟩ ⟨δ', hδ', h'⟩ => ⟨min δ δ', lt_min hδ hδ', fun x hx => hx.elim
      (fun hx => (min_le_left _ _).trans (h x hx)) fun hx => (min_le_right _ _).trans (h' x hx)⟩)
    hloc
  exact ⟨δ, hδ, fun t ht => h t ⟨zero_le, ht⟩⟩

lemma away_of_regular {v : S07.CornerPath} (h : S07.CornerRegular v) (a : S07.Side) :
    AwayFromZero v a := by
  obtain ⟨-, -, -, hpos, hleft, -, -⟩ := h
  intro T hT
  refine cadlag_lower (cadlag_side v a) (fun t ht => ?_) fun t ht h0 => ?_
  · have := hpos t ((ENNReal.coe_le_coe.2 ht).trans_lt hT)
    cases a
    · exact this.1
    · exact this.2
  · exact hleft a t h0 ((ENNReal.coe_le_coe.2 ht).trans_lt hT)

/-- Convergence on compacts gives a lower bound for the discrete side lengths. -/
lemma eventually_low {X : ℕ → VectorPath} {v : S07.CornerPath} {a : S07.Side}
    (hX : PreterminalJ1 X v) (hv : AwayFromZero v a) {T : ℝ≥0} (hT : (T : ℝ≥0∞) < v.1) :
    ∃ δ > (0 : ℝ), ∀ᶠ n in atTop, ∀ t ≤ T, δ ≤ S07.coordinate a (vectorEval (X n) t) := by
  obtain ⟨S, hTS, hS⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hT
  have hTS' : (T : ℝ) < S := by exact_mod_cast hTS
  obtain ⟨δ, hδ, h⟩ := hv S hS
  refine ⟨δ / 2, half_pos hδ, ?_⟩
  filter_upwards [hX S hS (min (δ / 2) (S - T)) (lt_min (half_pos hδ) (by linarith))]
    with n ⟨l, hl, hd⟩ t ht
  have h1 := abs_lt.1 ((hl S le_rfl).trans_le (min_le_right _ _))
  have hts : t ≤ l S := by
    rw [← NNReal.coe_le_coe]
    have : (t : ℝ) ≤ T := NNReal.coe_le_coe.2 ht
    linarith
  have h2 : l.symm t ≤ S := (l.symm_apply_le).2 hts
  have h3 := (side_le_dist a _ _).trans_lt ((hd _ h2).trans_le (min_le_left _ _))
  rw [l.apply_symm_apply] at h3
  have h4 := h _ h2
  have h5 := (abs_lt.1 h3).1
  unfold S07.sidePath at h4
  linarith

/-- `w'` follows `w` strictly before the first crossing. -/
def Agrees (b : SideLengths) (a : Side) (h : ℕ) (w w' : PeelingSequence) : Prop :=
  ∀ j, (∀ i, crossingIndex b w a h = some i → j < i) → w' j = w j

lemma agrees_redirect (b : SideLengths) (a : Side) (h : ℕ) (w child : PeelingSequence) :
    Agrees b a h w (redirectSequence b w child a h) := by
  intro j hj
  unfold redirectSequence
  cases hc : crossingIndex b w a h with
  | none => rfl
  | some i => simp [hj i hc]

theorem redirect_marked {P : ℕ → ℝ} {b : ℕ → SideLengths} {w : ℕ → PeelingSequence}
    {v : S07.CornerPath} (hP : ∀ n, 1 < P n) (hP' : Tendsto P atTop atTop) {a : Side}
    {h : ℕ → ℕ} (hb : ∀ n, h n < (b n).get a)
    (hh : Tendsto (fun n => (h n : ℝ) / P n) atTop (𝓝 0))
    (hm : MarkedPreterminal P b w v) (hv : AwayFromZero v (continuumSide a))
    {w' : ℕ → PeelingSequence} (hw : ∀ n, Agrees (b n) a (h n) (w n) (w' n)) :
    MarkedPreterminal P (fun n => redirectStart (b n) a (h n)) w' v := by
  have agree : ∀ n K, (∀ m ≤ K, (h n : ℤ) < (b n).get a + disp (w n) a m) → ∀ j < K,
      w' n j = w n j := fun n K H j hj => hw n j fun i hi => hj.trans_le (le_crossing H hi)
  have hh' : Tendsto (fun n => ((h n : ℝ) + 1) / P n) atTop (𝓝 0) := by
    simpa [add_div] using hh.add (tendsto_const_nhds.div_atTop hP' : Tendsto (fun n => 1 / P n) _ _)
  -- the side stays longer than the request
  have low : ∀ T : ℝ≥0, (T : ℝ≥0∞) < v.1 → ∀ᶠ n in atTop, ∀ m ≤ count (P n) T,
      (h n : ℤ) < (b n).get a + disp (w n) a m := by
    intro T hT
    obtain ⟨δ, hδ, hl⟩ := eventually_low hm.1 hv hT
    filter_upwards [hl, hh.eventually_lt_const hδ] with n hn hn' m hm
    obtain ⟨t, ht, rfl⟩ := count_surj (hP n) hm
    have h1 := hn'.trans_le (hn t ht)
    rw [path_eval (hP n), div_lt_div_iff_of_pos_right (by linarith [hP n])] at h1
    exact_mod_cast h1
  refine ⟨fun T hT ε hε => ?_, fun t side hj => ?_⟩
  · obtain ⟨S, hTS, hS⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hT
    have hTS' : (T : ℝ) < S := by exact_mod_cast hTS
    filter_upwards [low S hS, hh'.eventually_lt_const (half_pos hε),
      hm.1 T hT (min (ε / 2) (S - T)) (lt_min (half_pos hε) (by linarith))]
      with n hn hn' ⟨l, hl, hd⟩
    refine ⟨l, fun t ht => ((hl t ht).trans_le (min_le_left _ _)).trans (by linarith),
      fun t ht => ?_⟩
    have h1 := abs_lt.1 ((hl t ht).trans_le (min_le_right _ _))
    have h2 : l t ≤ S := by
      rw [← NNReal.coe_le_coe]
      have : (t : ℝ) ≤ T := NNReal.coe_le_coe.2 ht
      linarith
    have h3 := path_redirect (hP n) (hb n) (t := l t)
      (w' := w' n) fun i hi =>
        agree n _ (fun m hm => hn m (hm.trans (count_mono _ h2))) i hi
    have h4 := (hd t ht).trans_le (min_le_left _ _)
    calc _ ≤ _ := dist_triangle _ (vectorEval (sequencePath (P n) (b n) (w n)) (l t)) _
      _ < ε / 2 + ε / 2 := by linarith
      _ = ε := by ring
  · obtain ⟨i, s, d, h1, h2, h3, h4, h5, h6⟩ := hm.2 t side hj
    obtain ⟨S, hTS, hS⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hj.2.1
    have hTS' : (t : ℝ) < S := by exact_mod_cast hTS
    have hi : ∀ᶠ n in atTop, i n < count (P n) S := by
      filter_upwards [h2.eventually_lt_const hTS'] with n hn using lt_count (hP n) hn
    refine ⟨i, s, fun n => redirectStart (d n) a (h n), ?_, h2, h3, h4, ?_, h6⟩
    · filter_upwards [h1, hi, low S hS] with n hn hin hl
      refine ⟨(agree n _ hl _ hin).trans hn.1, ?_, hn.2.2⟩
      exact before_redirect _ _ (fun j hj => agree n _ hl _ (hj.trans hin))
        (fun j hj => hl j (hj.trans hin.le)) hn.2.1
    · have hd : ∀ᶠ n in atTop, h n < (d n).get a := by
        filter_upwards [h1, hi, low S hS] with n hn hin hl
        have := before_get _ _ a _ _ hn.2.1
        have := hl (i n) hin.le
        omega
      by_cases hs : side = a
      · subst hs
        refine Tendsto.congr' ?_ (by simpa using h5.sub hh')
        filter_upwards [hd] with n hn
        rw [redirect_get, Nat.sub_sub, Nat.cast_sub (by omega), ← sub_div]
        push_cast; rfl
      · obtain rfl := eq_other hs
        refine Tendsto.congr (fun n => ?_) (by simpa using h5.add hh')
        rw [redirect_get_other, ← add_div]
        push_cast; ring_nf

end CriticalFK.P165
