import CriticalFK.P1230Window

/-! P1230: the detached disk of rank `i` is near to the jump of rank `i`, with its window. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical
namespace CriticalFK.P1230
open S48 S08 S07 P660 P909 P799 P658

variable {k : ℕ → ℕ} {q : ℕ → SideLengths × List F14.Step} {v : CornerPath} {st : ℕ → ℕ → ℕ} {w : ℕ → Window} {s : Option (ℝ × ℝ)}

theorem tendsto_ratio {k a b : ℕ → ℕ} (hk : Tendsto k atTop atTop) {x y : ℝ} (ha : Tendsto (fun n => (a n : ℝ) / k n) atTop (𝓝 x))
    (hb : Tendsto (fun n => (b n : ℝ) / k n) atTop (𝓝 y)) (hy : y ≠ 0) : Tendsto (fun n => (a n : ℝ) / b n) atTop (𝓝 (x / y)) := by
  refine (ha.div hb hy).congr' ((hk.eventually_gt_atTop 0).mono fun n hn => ?_)
  have : (k n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  exact div_div_div_cancel_right₀ this _ _

/-- A strict inequality in the limit decides whether something is inherited. -/
theorem top_ne (hP : Polarity v) (hR : CornerRegular v) (hF : P908.Free (startRim s) v) {i : ℕ} {t : ℝ≥0} {a : Side}
    (hj : jumpEnumeration v i = some (t, a)) : sidePath v a t ≠ top s v a t := by
  have hJ : IsJump v (t, a) := ((P142.isJumpEnumeration.2 v).1 _).2 ⟨_, hj⟩
  obtain ⟨-, b2, b3⟩ := start_std s
  have hown : ∀ p, (startRim s).own p = p := fun p => by simp [Rim.own, b2, b3]
  have h1 := hF i (t, a) hj
  simp only [hown] at h1
  unfold top
  rcases min_choice (room s v a) (lowest v a t) with h | h <;> rw [h]
  · cases a
    · have := h1.1 rfl
      intro h2; exact this (by unfold room at h2; linarith)
    · have := h1.2 rfl
      intro h2; exact this (by unfold room at h2; linarith)
  · exact land_ne hR hP hJ

/-- The windows, both cases. -/
theorem Bridge.near {t : ℝ≥0} {a : F14.Side} {e j c m : ℕ → ℕ} (h : Bridge k q w s v t a e j c m) (hk : Tendsto k atTop atTop)
    (hneg : sideJump v (continuumSide a) t < 0) (h0 : 0 ≤ sidePath v (continuumSide a) t)
    (hne : sidePath v (continuumSide a) t ≠ top s v (continuumSide a) t) {r : Option (ℝ × ℝ)}
    (h1 : sidePath v (continuumSide a) t < top s v (continuumSide a) t → r = some (share s v (continuumSide a) t))
    (h2 : ¬ sidePath v (continuumSide a) t < top s v (continuumSide a) t → r = none) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, Fit (sizeAt (q n) (e n)) (windows (w n) (q n) (e n)) ∧
      StartClose δ r (toStart (ratio (sizeAt (q n) (e n), windows (w n) (q n) (e n)))) := by
  set X := sidePath v (continuumSide a) t with hX
  set J := |sideJump v (continuumSide a) t| with hJ
  have hJ0 : 0 < J := abs_pos.2 hneg.ne
  have hJe : sideLeft v (continuumSide a) t - J = X := by rw [hJ, abs_of_neg hneg, sideJump]; ring
  have hc := tendsto_sub h.length h.child
  rw [hJe, max_eq_left h0] at hc
  have hm := tendsto_sub h.old hc
  have hj2 := large_of hk h.child hJ0 2
  by_cases hlt : X < top s v (continuumSide a) t
  · rw [max_eq_left (by linarith)] at hm
    rw [h1 hlt]
    have hr := tendsto_ratio hk hm h.child hJ0.ne'
    set ρ := (top s v (continuumSide a) t - X) / J with hρ
    filter_upwards [h.window, h.size, hj2, large_of hk hm (by linarith) 2, h.le, hr.eventually (Metric.ball_mem_nhds _ hδ)] with n g1 g2 g3 g4 g5 g6
    rw [g1, g2, ite_eq_right (by omega)]
    rw [Real.dist_eq] at g6
    have hj0 : (j n : ℝ) ≠ 0 := by have : 0 < j n := by omega
                                   exact_mod_cast this.ne'
    have hle : m n - (c n - j n) ≤ j n := by omega
    cases a
    · refine ⟨⟨g3, fun p hp => ?_⟩, ?_⟩
      · obtain rfl := Option.some.inj hp
        dsimp only; omega
      · change |(1 - ρ) - ((j n - (m n - (c n - j n)) : ℕ) : ℝ) / j n| < δ ∧ |(1 : ℝ) - (j n : ℝ) / j n| < δ
        rw [Nat.cast_sub hle, sub_div, div_self hj0]
        refine ⟨?_, by simpa using hδ⟩
        rwa [show (1 - ρ) - (1 - ((m n - (c n - j n) : ℕ) : ℝ) / j n) = ((m n - (c n - j n) : ℕ) : ℝ) / j n - ρ by ring]
    · refine ⟨⟨g3, fun p hp => ?_⟩, ?_⟩
      · obtain rfl := Option.some.inj hp
        dsimp only; omega
      · change |(0 : ℝ) - ((0 : ℕ) : ℝ) / j n| < δ ∧ |ρ - ((m n - (c n - j n) : ℕ) : ℝ) / j n| < δ
        refine ⟨by simpa using hδ, ?_⟩
        rwa [abs_sub_comm]
  · have hgt : top s v (continuumSide a) t < X := lt_of_le_of_ne (not_lt.1 hlt) hne.symm
    rw [h2 hlt]
    filter_upwards [h.window, h.size, hj2, less_of hk h.old hc hgt] with n g1 g2 g3 g4
    rw [g1, g2, ite_eq_left (by omega)]
    exact ⟨⟨g3, fun p hp => by cases hp⟩, trivial⟩

/-- A positive jump: a birth. -/
theorem Near.face (h : Near k q v st) {i : ℕ} {t : ℝ≥0} {a : Side} (hj : jumpEnumeration v i = some (t, a)) (hpos : 0 < sideJump v a t) (w : ℕ → Window) :
    ∀ᶠ n in atTop, windows (w n) (q n) (st i n) = none := by
  filter_upwards [h.jump i t a hj 1 one_pos] with n ⟨s', c, g1, g2, _, g4, _⟩
  rw [P488.before_word _ _ (List.getElem?_eq_some_iff.1 g1).1.le] at g2
  unfold windows
  rw [windowsFrom_eq _ _ _ _ _ _ g1 g2]
  cases s' with
  | face s runs => rfl
  | bridge s j =>
    exfalso
    rw [sign_pos hpos] at g4
    have h1 : ((F14.Step.bridge s j).increment : ℝ) < 0 := by
      have : (0 : ℝ) ≤ j := Nat.cast_nonneg _
      simp only [F14.Step.increment]; push_cast; linarith
    rw [sign_neg h1] at g4
    exact absurd g4 (by decide)

/-- What the limit satisfies almost surely, and the start of the finite sides. -/
structure Setup (k : ℕ → ℕ) (q : ℕ → SideLengths × List F14.Step) (w : ℕ → Window) (s : Option (ℝ × ℝ)) (v : CornerPath) (st : ℕ → ℕ → ℕ) : Prop where
  near : Near k q v st
  starts : Starts k w s
  corner : CornerRegular v
  polar : Polarity v
  plain : P908.Plain v
  pathGood : PathGood v
  free : P908.Free (startRim s) v
  aim : sidePath v .left 0 ∈ Ioo (startRim s).lo (startRim s).hi
  one : (startRim s).hi ≤ 1
  perimeter : sidePath v .left 0 + sidePath v .right 0 = 1
  sides : ∀ a, Tendsto (fun n => ((q n).1.get a : ℝ) / k n) atTop (𝓝 (sidePath v (continuumSide a) 0))

theorem side_of (a : Side) : ∃ a' : F14.Side, continuumSide a' = a := by cases a <;> [exact ⟨.left, rfl⟩; exact ⟨.right, rfl⟩]

theorem Setup.jump (h : Setup k q w s v st) (i : ℕ) : ∃ t a, jumpEnumeration v (bySize v i) = some (t, continuumSide a) ∧
    sideJump v (continuumSide a) t ≠ 0 := by
  obtain ⟨⟨t, a⟩, hj⟩ := Option.isSome_iff_exists.1 (P910.bySize_rank h.corner.2.1 h.plain.2 i).1
  obtain ⟨a', rfl⟩ := side_of a
  exact ⟨t, a', hj, (((P142.isJumpEnumeration.2 v).1 _).2 ⟨_, hj⟩).2.2⟩

theorem Setup.step (h : Setup k q w s v st) (i : ℕ) {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ n in atTop, StepNear s δ (k n) (w n) (q n) v i := by
  obtain ⟨t, a, hj, hne⟩ := h.jump i
  have hsome : (jumpEnumeration v (bySize v i)).isSome := by rw [hj]; rfl
  have hk := h.near.size
  -- the window
  have hwin : ∀ᶠ n in atTop, Fit (sizeAt (q n) (st (bySize v i) n)) (windows (w n) (q n) (st (bySize v i) n)) ∧
      StartClose δ (toStart (kidStart s v i)) (toStart (ratio (sizeAt (q n) (st (bySize v i) n), windows (w n) (q n) (st (bySize v i) n)))) := by
    rcases hne.lt_or_gt with hneg | hpos
    · obtain ⟨j, c, m, hB⟩ := h.near.bridge h.starts h.one h.sides h.aim h.perimeter h.plain.1 hj hneg
      have h1 := kid_neg h.plain hj hneg h.aim
      refine hB.near hk hneg (h.plain.1 _ _) (top_ne h.polar h.corner h.free hj) (fun hlt => (h1.2 hlt).2) (fun hlt => ?_) hδ
      have : ¬ Inherits s v i := fun h2 => hlt (h1.1.1 h2)
      simp [kidStart, toStart, this]
    · have hI := kid_pos (s := s) h.plain hj hpos
      have hx : Tendsto (fun n => (sizeAt (q n) (st (bySize v i) n) : ℝ) / k n) atTop (𝓝 (jumpSize v (bySize v i))) :=
        Metric.tendsto_nhds.2 fun ε hε => (h.near.sizes hsome hε).mono fun n hn => by rw [Real.dist_eq]; exact hn.2
      filter_upwards [h.near.face hj hpos w, large_of hk hx (P660.jump_pos hsome) 2] with n g1 g2
      rw [g1]
      refine ⟨⟨g2, fun p hp => by cases hp⟩, ?_⟩
      have : toStart (kidStart s v i) = none := by simp [kidStart, toStart, hI]
      rw [this]
      trivial
  filter_upwards [hwin, h.near.pick_eq h.corner.2.1 h.plain.2 i, h.near.sizes hsome hδ, h.near.jump _ _ _ hj δ hδ] with n h1 h2 h3 h4
  unfold StepNear
  rw [h2]
  exact ⟨h3.1, h3.2, h1.1, h1.2, _, hj, h4⟩

end CriticalFK.P1230
