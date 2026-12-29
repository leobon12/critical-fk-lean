import CriticalFK.P1230Low
import CriticalFK.P1230Rank
import CriticalFK.P1230Kid

/-! P1230: the windows of the detached disks converge to those of the limit. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical
namespace CriticalFK.P1230
open S48 S08 S07 P660 P909 P799 P658

theorem sub_div_eq (a b k : ℕ) : ((a - b : ℕ) : ℝ) / k = max ((a : ℝ) / k - (b : ℝ) / k) 0 := by
  rcases le_total b a with h | h
  · rw [Nat.cast_sub h, sub_div, max_eq_left]
    have : (b : ℝ) / k ≤ (a : ℝ) / k := by gcongr
    linarith
  · rw [Nat.sub_eq_zero_of_le h, max_eq_right]
    · simp
    · have : (a : ℝ) / k ≤ (b : ℝ) / k := by gcongr
      linarith

theorem tendsto_sub {k a b : ℕ → ℕ} {x y : ℝ} (ha : Tendsto (fun n => (a n : ℝ) / k n) atTop (𝓝 x)) (hb : Tendsto (fun n => (b n : ℝ) / k n) atTop (𝓝 y)) :
    Tendsto (fun n => ((a n - b n : ℕ) : ℝ) / k n) atTop (𝓝 (max (x - y) 0)) := by
  simp only [sub_div_eq]
  exact (ha.sub hb).max tendsto_const_nhds

theorem tendsto_small {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) (c : ℕ) : Tendsto (fun n => (c : ℝ) / k n) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hk)

/-- A quantity of positive order is finally large. -/
theorem large_of {k a : ℕ → ℕ} (hk : Tendsto k atTop atTop) {x : ℝ} (ha : Tendsto (fun n => (a n : ℝ) / k n) atTop (𝓝 x)) (hx : 0 < x) (c : ℕ) :
    ∀ᶠ n in atTop, c ≤ a n := by
  filter_upwards [(tendsto_small hk c).eventually_lt ha hx, hk.eventually_gt_atTop 0] with n h1 h2
  have h3 : (0 : ℝ) < k n := by exact_mod_cast h2
  exact_mod_cast ((div_lt_div_iff_of_pos_right h3).1 h1).le

theorem less_of {k a b : ℕ → ℕ} (hk : Tendsto k atTop atTop) {x y : ℝ} (ha : Tendsto (fun n => (a n : ℝ) / k n) atTop (𝓝 x))
    (hb : Tendsto (fun n => (b n : ℝ) / k n) atTop (𝓝 y)) (h : x < y) : ∀ᶠ n in atTop, a n < b n := by
  filter_upwards [ha.eventually_lt hb h, hk.eventually_gt_atTop 0] with n h1 h2
  have h3 : (0 : ℝ) < k n := by exact_mod_cast h2
  exact_mod_cast (div_lt_div_iff_of_pos_right h3).1 h1

/-- The finite windows converge to the start of the limit. -/
structure Starts (k : ℕ → ℕ) (w : ℕ → Window) (s : Option (ℝ × ℝ)) : Prop where
  none : s = none → ∀ n, w n = none
  some : ∀ p, s = some p → ∃ y : ℕ → ℕ × ℕ, (∀ n, w n = some (y n)) ∧ Tendsto (fun n => ((y n).1 : ℝ) / k n) atTop (𝓝 p.1) ∧
    Tendsto (fun n => ((y n).2 : ℝ) / k n) atTop (𝓝 p.2)

variable {k : ℕ → ℕ} {q : ℕ → SideLengths × List F14.Step} {v : CornerPath} {st : ℕ → ℕ → ℕ} {w : ℕ → Window} {s : Option (ℝ × ℝ)}

/-- What the start window leaves. -/
theorem initial_tendsto (hk : Tendsto k atTop atTop) (hw : Starts k w s) (hs : (startRim s).hi ≤ 1)
    (hb : ∀ a, Tendsto (fun n => ((q n).1.get a : ℝ) / k n) atTop (𝓝 (sidePath v (continuumSide a) 0)))
    (hL : sidePath v .left 0 ∈ Ioo (startRim s).lo (startRim s).hi) (hP : sidePath v .left 0 + sidePath v .right 0 = 1) (a : F14.Side) :
    Tendsto (fun n => ((initialCounts (w n) (q n).1).get a : ℝ) / k n) atTop (𝓝 (room s v (continuumSide a))) := by
  have b1 : Tendsto (fun n => ((q n).1.left : ℝ) / k n) atTop (𝓝 (sidePath v .left 0)) := hb .left
  have b2 : Tendsto (fun n => ((q n).1.right : ℝ) / k n) atTop (𝓝 (sidePath v .right 0)) := hb .right
  cases s with
  | none =>
    have h1 := hw.none rfl
    simp only [h1, initialCounts]
    have : room none v (continuumSide a) = sidePath v (continuumSide a) 0 := by
      cases a
      · change sidePath v .left 0 - 0 = _; rw [sub_zero]; rfl
      · change 1 - sidePath v .left 0 = sidePath v .right 0; linarith
    rw [this]; exact hb a
  | some p =>
    obtain ⟨y, h1, h2, h3⟩ := hw.some p rfl
    have hL1 : p.1 < sidePath v .left 0 := hL.1
    have hL2 : sidePath v .left 0 < p.2 := hL.2
    have hp : p.2 ≤ 1 := hs
    simp only [h1, initialCounts]
    have add1 : ∀ (f : ℕ → ℕ) (x : ℝ) (c : ℕ), Tendsto (fun n => (f n : ℝ) / k n) atTop (𝓝 x) → Tendsto (fun n => ((f n + c : ℕ) : ℝ) / k n) atTop (𝓝 x) := by
      intro f x c hf
      have := hf.add (tendsto_small hk c)
      rw [add_zero] at this
      refine this.congr fun n => ?_
      push_cast; ring
    cases a
    · have h4 : Tendsto (fun n => ((max (y n).1 1 : ℕ) : ℝ) / k n) atTop (𝓝 (max p.1 0)) := by
        refine (h2.max (tendsto_small hk 1)).congr fun n => ?_
        rw [Nat.cast_max, max_div_div_right (Nat.cast_nonneg _)]
      have hp0 : 0 ≤ p.1 := ge_of_tendsto' h2 fun n => by positivity
      have h5 := tendsto_sub (add1 _ _ 1 b1) h4
      rw [max_eq_left hp0, max_eq_left (by linarith)] at h5
      exact h5
    · have h5 := b2.min (tendsto_sub h3 (add1 _ _ 2 b1))
      rw [max_eq_left (by linarith), min_eq_right (by linarith)] at h5
      refine h5.congr fun n => ?_
      change min _ _ = ((min (q n).1.right ((y n).2 - ((q n).1.left + 2)) : ℕ) : ℝ) / k n
      rw [Nat.cast_min, min_div_div_right (Nat.cast_nonneg _)]

theorem counts_le' (w : Window) (b : SideLengths) (a : F14.Side) : (initialCounts w b).get a ≤ b.get a := by
  cases w with
  | none => exact le_rfl
  | some p => cases a
              · change b.left + 1 - max p.1 1 ≤ b.left; omega
              · exact min_le_left _ _

/-- The bridge of a negative jump: its numbers and the count of old slots before it. -/
structure Bridge (k : ℕ → ℕ) (q : ℕ → SideLengths × List F14.Step) (w : ℕ → Window) (s : Option (ℝ × ℝ)) (v : CornerPath) (t : ℝ≥0) (a : F14.Side)
    (e j c m : ℕ → ℕ) : Prop where
  step : ∀ᶠ n in atTop, (q n).2[e n]? = some (.bridge a (j n))
  before : ∀ᶠ n in atTop, ∃ d, runLengths (q n).1 ((q n).2.take (e n)) = some d ∧ d.get a = c n
  count : ∀ n, m n = (kept (q n).1 (initialCounts (w n) (q n).1) (q n).2 (e n)).get a
  child : Tendsto (fun n => (j n : ℝ) / k n) atTop (𝓝 |sideJump v (continuumSide a) t|)
  length : Tendsto (fun n => (c n : ℝ) / k n) atTop (𝓝 (sideLeft v (continuumSide a) t))
  old : Tendsto (fun n => (m n : ℝ) / k n) atTop (𝓝 (top s v (continuumSide a) t))
  le : ∀ᶠ n in atTop, m n ≤ c n
  size : ∀ᶠ n in atTop, sizeAt (q n) (e n) = j n

/-- A negative jump is matched with a bridge. -/
theorem bridge_step {ε : ℝ} {k : ℕ} {t : ℝ≥0} {a : Side} (hk : (0 : ℝ) < k) (h1 : ε ≤ |sideJump v a t| / 2)
    (h2 : 2 / (k : ℝ) < |sideJump v a t| / 2) (hneg : sideJump v a t < 0) {s : F14.Step} (h : |(s.increment : ℝ) / k - sideJump v a t| < ε) :
    s = .bridge s.side s.child := by
  cases s with
  | bridge s j => rfl
  | face s runs =>
    exfalso
    have h3 := (abs_lt.1 h).2
    have h4 : ((F14.Step.face s runs).increment : ℝ) = runs.length - 2 := by simp [F14.Step.increment]
    have h5 : -(2 / (k : ℝ)) ≤ ((F14.Step.face s runs).increment : ℝ) / k := by
      rw [h4, ← neg_div]; gcongr
      have : (0 : ℝ) ≤ runs.length := Nat.cast_nonneg _
      linarith
    rw [abs_of_neg hneg] at h1 h2
    linarith

theorem Near.bridge (h : Near k q v st) (hw : Starts k w s) (hs : (startRim s).hi ≤ 1)
    (hb : ∀ a, Tendsto (fun n => ((q n).1.get a : ℝ) / k n) atTop (𝓝 (sidePath v (continuumSide a) 0)))
    (hL : sidePath v .left 0 ∈ Ioo (startRim s).lo (startRim s).hi) (hP : sidePath v .left 0 + sidePath v .right 0 = 1)
    (hnn : ∀ a t, 0 ≤ sidePath v a t) {i : ℕ} {t : ℝ≥0} {a : F14.Side} (hj : jumpEnumeration v i = some (t, continuumSide a))
    (hneg : sideJump v (continuumSide a) t < 0) : ∃ j c m, Bridge k q w s v t a (st i) j c m := by
  have hJ : IsJump v (t, continuumSide a) := ((P142.isJumpEnumeration.2 v).1 _).2 ⟨_, hj⟩
  have hJ0 : 0 < |sideJump v (continuumSide a) t| := abs_pos.2 hneg.ne
  have hinj : ∀ s' : F14.Side, continuumSide s' = continuumSide a → s' = a := fun s' => by cases s' <;> cases a <;> simp [continuumSide]
  set L := fun n => (runLengths (q n).1 ((q n).2.take (st i n))).getD ⟨0, 0⟩ with hLdef
  -- everything which one scale tells
  have key : ∀ ε > 0, ∀ᶠ n in atTop, (q n).2[st i n]? = some (.bridge a (sizeAt (q n) (st i n))) ∧
      runLengths (q n).1 ((q n).2.take (st i n)) = some (L n) ∧ |stepTime (k n) (st i n) - t| < ε ∧
      |(sizeAt (q n) (st i n) : ℝ) / k n - (|sideJump v (continuumSide a) t|)| < ε ∧
      |((L n).get a : ℝ) / k n - sideLeft v (continuumSide a) t| < ε := by
    intro ε hε
    filter_upwards [h.jump i t _ hj (min ε (|sideJump v (continuumSide a) t| / 2)) (by positivity), h.size.eventually_gt_atTop 0,
      (tendsto_small h.size 2).eventually (gt_mem_nhds (show 0 < |sideJump v (continuumSide a) t| / 2 by positivity))] with n hn hk0 h2
    obtain ⟨s', c, g1, g2, g3, -, g5, g6, g7, g8, g9⟩ := JumpNear.read hn
    have hk : (0 : ℝ) < k n := by exact_mod_cast hk0
    obtain rfl := hinj _ g3
    have g10 := bridge_step hk (min_le_right _ _) (by exact_mod_cast h2) hneg g7
    have hLn : L n = c := by rw [hLdef]; dsimp only; rw [g2]; rfl
    rw [hLn]
    refine ⟨?_, g2, g6.trans_le (min_le_left _ _), g8.trans_le (min_le_left _ _), g9.trans_le (min_le_left _ _)⟩
    rw [g1, g5, ← g10]
  have lim : ∀ (f : ℕ → ℝ) (x : ℝ), (∀ ε > 0, ∀ᶠ n in atTop, |f n - x| < ε) → Tendsto f atTop (𝓝 x) := fun f x hf =>
    Metric.tendsto_nhds.2 fun ε hε => (hf ε hε).mono fun n hn => by rw [Real.dist_eq]; exact hn
  refine ⟨fun n => sizeAt (q n) (st i n), fun n => (L n).get a, fun n => (kept (q n).1 (initialCounts (w n) (q n).1) (q n).2 (st i n)).get a, ?_⟩
  refine ⟨(key 1 one_pos).mono fun n hn => hn.1, (key 1 one_pos).mono fun n hn => ⟨_, hn.2.1, rfl⟩, fun n => rfl,
    lim _ _ fun ε hε => (key ε hε).mono fun n hn => hn.2.2.2.1, lim _ _ fun ε hε => (key ε hε).mono fun n hn => hn.2.2.2.2, ?_, ?_, .of_forall fun n => rfl⟩
  · exact kept_near h.size h.runs (.of_forall fun n a => counts_le' _ _ a) h.path hJ (lim _ _ fun ε hε => (key ε hε).mono fun n hn => hn.2.2.1)
      (fun ε hε => (key ε hε).mono fun n hn => ⟨_, hn.2.1, hn.2.2.2.2⟩) hnn (initial_tendsto h.size hw hs hb hL hP a)
  · exact (key 1 one_pos).mono fun n hn => (kept_spec _ _ _ _ (fun a => counts_le' _ _ a) a).2.1 _ le_rfl _ hn.2.1

/-- The window of a bridge. -/
theorem Bridge.window {t : ℝ≥0} {a : F14.Side} {e j c m : ℕ → ℕ} (h : Bridge k q w s v t a e j c m) : ∀ᶠ n in atTop,
    windows (w n) (q n) (e n) = if m n - (c n - j n) = 0 then none else
      some (match (generalizing := false) a with | .left => (j n - (m n - (c n - j n)), j n) | .right => (0, m n - (c n - j n))) := by
  filter_upwards [h.step, h.before] with n h1 ⟨d, h2, h3⟩
  unfold windows
  rw [windowsFrom_eq _ _ _ _ _ _ h1 h2, h.count, ← h3]
  cases a <;> rfl

end CriticalFK.P1230
