import CriticalFK.P1590Labels
import CriticalFK.P1590Limit
import CriticalFK.P1590Spot

/-! P1590: at one coupled sample the detached disk of rank `i` has the limit size and the limit mode. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Classical
namespace CriticalFK.P1590
open I01 P564 P1193 S07 S48 S08 P660 P908 P1230
open P1727 (Nice Coupled lowLim highLim rank_exists)

theorem sep_ne {v : CornerPath} (hR : CornerRegular v) {t : ℝ≥0} {a : Side} (hj : IsJump v (t, a)) {h : ℝ} (hs : Sep v a h) :
    sidePath v a t ≠ h ∧ lowest v a t ≠ h := by
  obtain ⟨ε, hε, h1⟩ := hs t hj.2.1
  have hbd : BddBelow (sidePath v a '' {r | r < t}) := ⟨0, by rintro _ ⟨r, -, rfl⟩; exact P183.sidePath_nonneg hR a r⟩
  constructor
  · intro he
    have := h1 t le_rfl
    rw [he, sub_self, abs_zero] at this; linarith
  · intro he
    obtain ⟨_, ⟨r, h2, rfl⟩, h3⟩ := exists_lt_of_csInf_lt (s := sidePath v a '' {r | r < t}) ⟨_, 0, hj.1, rfl⟩
      (show sInf (sidePath v a '' {r | r < t}) < h + ε by change lowest v a t < _; linarith)
    have h4 : lowest v a t ≤ sidePath v a r := csInf_le hbd ⟨r, h2, rfl⟩
    have h5 := h1 r (le_of_lt h2)
    rw [abs_of_nonneg (by linarith)] at h5; linarith

theorem add_lim {k : ℕ → ℕ} {f g : ℕ → ℝ} {y z : ℝ} (hf : Tendsto (fun n => f n / k n) atTop (𝓝 y))
    (hg : Tendsto (fun n => g n / k n) atTop (𝓝 z)) : Tendsto (fun n => (f n + g n) / k n) atTop (𝓝 (y + z)) :=
  (hf.add hg).congr fun _ => (add_div _ _ _).symm

theorem const_lim {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) (c : ℝ) : Tendsto (fun n => c / k n) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hk)

/-- Everything at one sample. -/
structure Sample (N : ℕ → ℕ) (M : ℕ → EntryMode) (m : EntryMode) (e : EntryExtra) (x : ℕ → ℝ) (u : ℝ) (q : ℕ → Word) (v : CornerPath) : Prop where
  size : Tendsto N atTop atTop
  mode : Tendsto M atTop (𝓝 m)
  extra : Tendsto (fun n => entryExtra (M n)) atTop (𝓝 e)
  labels : Labels x e.1 e.2.1 e.2.2
  eq : ∀ l, m.2.2.1 l = .inr (x l)
  aim : u ∈ Ioo e.2.1 e.2.2
  per : ∀ n, (splitAt (N n) (M n)).perimeter = N n
  left : Tendsto (fun n => ((splitAt (N n) (M n)).left : ℝ) / N n) atTop (𝓝 u)
  right : Tendsto (fun n => ((splitAt (N n) (M n)).right : ℝ) / N n) atTop (𝓝 (1 - u))
  coupled : Coupled N (fun n => splitAt (N n) (M n)) q v
  nice : ∀ l, Nice v u (fun _ => x l) (fun _ => x l)
  ends : Nice v u (fun _ => e.2.1) (fun _ => e.2.2)

variable {N : ℕ → ℕ} {M : ℕ → EntryMode} {m : EntryMode} {e : EntryExtra} {x : ℕ → ℝ} {u : ℝ} {q : ℕ → Word} {v : CornerPath}

/-- The labels avoid the window of a negative jump. -/
theorem Sample.generic (h : Sample N M m e x u q v) {t : ℝ≥0} {a : Side} (hJ : IsJump v (t, a)) :
    (∀ l, e.1 l = true → x l ≠ (cut u a (sidePath v a t) (lowest v a t) |sideJump v a t|).1 ∧
      x l ≠ (cut u a (sidePath v a t) (lowest v a t) |sideJump v a t|).2.1) ∧
    max e.2.1 (cut u a (sidePath v a t) (lowest v a t) |sideJump v a t|).1 ≠ min e.2.2 (cut u a (sidePath v a t) (lowest v a t) |sideJump v a t|).2.1 := by
  have hR := h.ends.regular
  have hu := h.aim
  have hL := h.labels
  have hz : 0 < sidePath v a t := P183.sidePath_pos hR a hJ.2.1
  have hy : 0 ≤ lowest v a t := P908.lowest_nonneg (P183.sidePath_nonneg hR) a t
  have hy0 : lowest v a t ≤ sidePath v a 0 := P1943.lowest_le (P183.sidePath_nonneg hR) a hJ.1
  have hzy := land_ne hR h.ends.polar hJ
  have h0 := h.ends.start
  constructor
  · intro l hl
    have hx := hL.mem l hl
    cases a
    · have h1 : lowLim u .left (x l) (x l) ≠ sidePath v .left 0 := by
        rw [h0.1]; change max (u - x l) 0 ≠ u
        have : 0 < x l := hL.low.trans_lt hx.1
        exact (max_lt (by linarith) (by linarith [hL.low, hu.1])).ne
      obtain ⟨h2, h3⟩ := sep_ne hR hJ ((h.nice l).low 0 .left h1)
      change _ ≠ max (u - x l) 0 at h2
      change _ ≠ max (u - x l) 0 at h3
      change x l ≠ u - _ ∧ x l ≠ u - _
      constructor
      · intro he; apply h3; rw [he, sub_sub_cancel, max_eq_left hy]
      · intro he; apply h2; rw [he, sub_sub_cancel, max_eq_left hz.le]
    · have h1 : lowLim u .right (x l) (x l) ≠ sidePath v .right 0 := by
        rw [h0.2]; change max (x l - u) 0 ≠ 1 - u
        have : x l < 1 := hx.2.trans_le hL.high
        exact (max_lt (by linarith) (by linarith [hL.high, hu.2])).ne
      obtain ⟨h2, h3⟩ := sep_ne hR hJ ((h.nice l).low 0 .right h1)
      change _ ≠ max (x l - u) 0 at h2
      change _ ≠ max (x l - u) 0 at h3
      change x l ≠ u + _ ∧ x l ≠ u + _
      constructor
      · intro he; apply h2; rw [he, add_sub_cancel_left, max_eq_left hz.le]
      · intro he; apply h3; rw [he, add_sub_cancel_left, max_eq_left hy]
  · -- the end of the arc on this side
    have key : ∀ T : ℝ, (T ≠ sidePath v a 0 → Sep v a T) → min T (lowest v a t) ≠ sidePath v a t := fun T hT he => by
      by_cases hc : T = sidePath v a 0
      · rw [min_eq_right (by rw [hc]; exact hy0)] at he; exact hzy he.symm
      · rcases min_choice T (lowest v a t) with g | g <;> rw [g] at he
        · exact (sep_ne hR hJ (hT hc)).1 he.symm
        · exact hzy he.symm
    cases a
    · have h1 := key (u - e.2.1) fun hc => by
        have := h.ends.high 0 .left
        change max (u - e.2.1) 0 ≠ _ → Sep v .left (max (u - e.2.1) 0) at this
        rw [max_eq_left (by linarith [hu.1])] at this
        exact this hc
      change max e.2.1 (u - _) ≠ min e.2.2 (u - _)
      rw [min_eq_right (by linarith [hu.2])]
      intro he; apply h1
      have : min (u - e.2.1) (lowest v .left t) = u - max e.2.1 (u - lowest v .left t) := by
        rw [← min_sub_sub_left, sub_sub_cancel]
      rw [this, he, sub_sub_cancel]
    · have h1 := key (e.2.2 - u) fun hc => by
        have := h.ends.high 0 .right
        change max (e.2.2 - u) 0 ≠ _ → Sep v .right (max (e.2.2 - u) 0) at this
        rw [max_eq_left (by linarith [hu.2])] at this
        exact this hc
      change max e.2.1 (u + _) ≠ min e.2.2 (u + _)
      rw [max_eq_right (by linarith [hu.1])]
      intro he; apply h1
      have : min (e.2.2 - u) (lowest v .right t) = min e.2.2 (u + lowest v .right t) - u := by
        rw [← min_sub_sub_right, add_sub_cancel_left]
      rw [this, ← he, add_sub_cancel_left]

/-- **A bridge at a negative jump**: slots and limits. -/
theorem Sample.fit (h : Sample N M m e x u q v) {t : ℝ≥0} {a : F14.Side} {s j c K : ℕ → ℕ}
    (hB : Bridge N q (fun _ => none) none v t a s j c K) (hJ : IsJump v (t, continuumSide a)) (hneg : sideJump v (continuumSide a) t < 0) :
    Fit N x e.1 e.2.1 e.2.2 (cut u (continuumSide a) (sidePath v (continuumSide a) t) (lowest v (continuumSide a) t) |sideJump v (continuumSide a) t|).1
      (cut u (continuumSide a) (sidePath v (continuumSide a) t) (lowest v (continuumSide a) t) |sideJump v (continuumSide a) t|).2.1
      (cut u (continuumSide a) (sidePath v (continuumSide a) t) (lowest v (continuumSide a) t) |sideJump v (continuumSide a) t|).2.2.1
      (cut u (continuumSide a) (sidePath v (continuumSide a) t) (lowest v (continuumSide a) t) |sideJump v (continuumSide a) t|).2.2.2
      (fun n l => childSpot (q n) (s n) (slotOf (N n) ((M n).2.2.1 l))) (fun n l => slotOf (N n) ((M n).2.2.1 l)) (fun n => (j n : ℝ))
      (fun n => first a (q n).1.left (c n) (j n) (K n)) (fun n => last a (q n).1.left (c n) (j n) (K n)) (fun n => source a (q n).1.left (c n) (j n))
      (fun n => (entryExtra (M n)).2.1 * N n - 1) (fun n => (entryExtra (M n)).2.2 * N n) := by
  have hR := h.ends.regular
  have hk := h.size
  have hL := h.labels
  have hq1 := h.coupled.1
  have hz : 0 < sidePath v (continuumSide a) t := P183.sidePath_pos hR _ hJ.2.1
  have hle := P1943.lowest_le (P183.sidePath_nonneg hR) (continuumSide a) hJ.1
  have hold := hB.old
  have htop : top none v (continuumSide a) t = lowest v (continuumSide a) t := by
    have : room none v (continuumSide a) = sidePath v (continuumSide a) 0 := by
      cases a
      · change sidePath v .left 0 - 0 = _; rw [sub_zero]; rfl
      · change 1 - sidePath v .left 0 = sidePath v .right 0; rw [h.ends.start.1, h.ends.start.2]
    unfold top; rw [this]; exact min_eq_right hle
  rw [htop] at hold
  have hz' : sideLeft v (continuumSide a) t - |sideJump v (continuumSide a) t| = sidePath v (continuumSide a) t := by
    rw [abs_of_neg hneg, sideJump]; ring
  have hcj := sub_lim (f := fun n => (c n : ℝ)) (g := fun n => (j n : ℝ)) hB.length hB.child
  rw [hz'] at hcj
  have hu : Tendsto (fun n => ((q n).1.left : ℝ) / N n) atTop (𝓝 u) := by simp only [(hq1 _).1]; exact h.left
  have hjc : ∀ᶠ n in atTop, j n ≤ c n := by
    filter_upwards [lt_of_lim hk hB.child hB.length (by linarith)] with n hn using by exact_mod_cast hn.le
  have hsome : ∀ᶠ n in atTop, ∃ d : SideLengths, (q n).2[s n]? = some (.bridge a (j n)) ∧ runLengths (q n).1 ((q n).2.take (s n)) = some d ∧
      j n ≤ d.get a ∧ d.get a = c n ∧ (P1230.kept (q n).1 (q n).1 (q n).2 (s n)).get a = K n := by
    filter_upwards [hB.step, hB.before, hjc] with n g1 ⟨d, g2, g3⟩ g4
    exact ⟨d, g1, g2, by rw [g3]; exact g4, g3, (hB.count n).symm⟩
  have hgen := h.generic hJ
  have h1 := const_lim hk 1
  have h2 := const_lim hk 2
  have hflo : Tendsto (fun n => (entryExtra (M n)).2.1) atTop (𝓝 e.2.1) := ((continuous_fst.comp continuous_snd).tendsto e).comp h.extra
  have hfhi : Tendsto (fun n => (entryExtra (M n)).2.2) atTop (𝓝 e.2.2) := ((continuous_snd.comp continuous_snd).tendsto e).comp h.extra
  have hmul : ∀ {f : ℕ → ℝ} {y : ℝ}, Tendsto f atTop (𝓝 y) → Tendsto (fun n => f n * N n / N n) atTop (𝓝 y) := fun hf =>
    hf.congr' ((hk.eventually_gt_atTop 0).mono fun n hn => (mul_div_cancel_right₀ _ (by exact_mod_cast hn.ne')).symm)
  refine ⟨hk, ?_, ?_, fun l hl => slot_in hk h.mode (h.eq l) (hL.low.trans_lt (hL.mem l hl).1) ((hL.mem l hl).2.trans_le hL.high), fun l hl => ?_,
    ?_, ?_, ?_, ?_, ?_, hmul hfhi, ?_, hgen.1, hgen.2⟩
  · filter_upwards [hsome] with n ⟨d, g1, g2, g3, g4, g5⟩ l s' hs
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := spot_some g1 g2 g3 hs
    rw [g4, g5] at a1 a2
    rw [g4] at a3
    rw [(hq1 n).1, h.per n] at a6
    obtain ⟨a7, a8⟩ := slot_bounds a5 a6
    exact ⟨a1, a2, a3, a7, a8, a4⟩
  · filter_upwards [hsome] with n ⟨d, g1, g2, g3, g4, g5⟩ l a1 a2
    exact spot_isSome g1 g2 g3 (by rw [g4, g5]; exact a1) (by rw [g4, g5]; exact a2)
  · filter_upwards [hsome, slot_out (n := N) h.extra hl] with n ⟨d, g1, g2, g3, _⟩ g4
    by_contra hc
    obtain ⟨s', hs⟩ := Option.ne_none_iff_exists'.1 hc
    have a6 := (spot_some g1 g2 g3 hs).2.2.2.2.2
    rw [(hq1 n).1, h.per n, g4] at a6
    exact lt_irrefl _ a6
  · cases a
    · have g := add_lim (sub_lim hu hold) h1; rw [add_zero] at g; exact g
    · have g := add_lim (add_lim hu h2) hcj; rw [add_zero] at g; exact g
  · cases a
    · have g := add_lim (sub_lim hu hcj) h1; rw [add_zero] at g; exact g
    · have g := add_lim (add_lim hu h2) hold; rw [add_zero] at g; exact g
  · cases a
    · have g := sub_lim (add_lim hu h1) hB.length
      rw [add_zero, show u - sideLeft v (continuumSide .left) t = u - sidePath v .left t - |sideJump v .left t| by
        have : sideLeft v .left t - |sideJump v .left t| = sidePath v .left t := hz'
        change u - sideLeft v .left t = _; linarith] at g
      exact g
    · have g := add_lim (add_lim hu h2) hcj; rw [add_zero] at g; exact g
  · cases a <;> exact hB.child
  · have g := sub_lim (hmul hflo) h1; rw [sub_zero] at g; exact g
  · cases a <;> exact abs_pos.2 hneg.ne

end CriticalFK.P1590
