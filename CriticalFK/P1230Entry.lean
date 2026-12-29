import CriticalFK.P1230Step
import CriticalFK.P1230Kept

/-! P1230: every entry of the root list finally goes to the same child on both sides. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical
namespace CriticalFK.P1230
open I01 S48 S08 S07 P660 P909 P799 P658

variable {X : ℕ → FanInput} {w : ℕ → Window} {s : Option (ℝ × ℝ)} {v : CornerPath} {st : ℕ → ℕ → ℕ} {m : ℕ → ℝ}

/-- The entry `j` of the root at the scale `n`. -/
def entry (X : ℕ → FanInput) (n j : ℕ) : ℝ := match joinedDisk (X n).1.2 with | none => 0 | some J => targetSeed (X n).2 J.interior.key j

/-- Its slot. -/
def slotAt (X : ℕ → FanInput) (j n : ℕ) : ℕ := P842.slot (X n).1.1 (entry X n j)

/-- The numbers of the root list in the limit. -/
structure Entries (X : ℕ → FanInput) (s : Option (ℝ × ℝ)) (v : CornerPath) (m : ℕ → ℝ) : Prop where
  lim : ∀ j, Tendsto (fun n => entry X n j) atTop (𝓝 (m j))
  unit : ∀ j, m j ∈ Ioo (0 : ℝ) 1
  ends : ∀ j, m j ≠ (startRim s).lo ∧ m j ≠ (startRim s).hi
  target : ∃ j₀, m j₀ = sidePath v .left 0 ∧ (∀ i < j₀, m i ∉ Ioo (startRim s).lo (startRim s).hi) ∧
    ∀ j ≠ j₀, ∀ a, height v a (m j) ≠ 0 ∧ (0 < height v a (m j) → height v a (m j) < sidePath v a 0 → Swallow v a (height v a (m j)))

theorem slot_tendsto (hk : Tendsto (fun n => (X n).1.1) atTop atTop) (hE : Entries X s v m) (j : ℕ) :
    Tendsto (fun n => (slotAt X j n : ℝ) / (X n).1.1) atTop (𝓝 (m j)) := by
  have hm := hE.unit j
  have h1 : ∀ᶠ n in atTop, (entry X n j - 1 / (X n).1.1 ≤ (slotAt X j n : ℝ) / (X n).1.1) ∧ (slotAt X j n : ℝ) / (X n).1.1 ≤ entry X n j := by
    filter_upwards [hk.eventually_gt_atTop 0, (hE.lim j).eventually (Ioo_mem_nhds hm.1 hm.2)] with n h0 h2
    have hK : (0 : ℝ) < (X n).1.1 := by exact_mod_cast h0
    have h3 : slotAt X j n = ⌊entry X n j * (X n).1.1⌋₊ := by
      unfold slotAt
      rw [P957.slot_eq h0, Nat.mod_eq_of_lt]
      rw [Nat.floor_lt (mul_nonneg h2.1.le hK.le)]
      exact mul_lt_of_lt_one_left hK h2.2
    rw [h3]
    have h4 := Nat.floor_le (mul_nonneg h2.1.le hK.le)
    have h5 := Nat.lt_floor_add_one (entry X n j * (X n).1.1)
    refine ⟨?_, (div_le_iff₀ hK).2 h4⟩
    rw [le_div_iff₀ hK, sub_mul, one_div, inv_mul_cancel₀ hK.ne']
    linarith
  have h2 : Tendsto (fun n => entry X n j - 1 / ((X n).1.1 : ℝ)) atTop (𝓝 (m j)) := by
    have := (hE.lim j).sub (tendsto_small hk 1)
    simpa using this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h2 (hE.lim j) (h1.mono fun n h => h.1) (h1.mono fun n h => h.2)

/-- One scale is ready. -/
def ReadyAt (X : ℕ → FanInput) (w : ℕ → Window) (n : ℕ) : Prop := ∃ J t, Ready (X n) J (w n) t

theorem entry_eq {n : ℕ} {J} (hJ : joinedDisk (X n).1.2 = some J) (j : ℕ) : entrySlot (X n) J j = slotAt X j n := by
  unfold slotAt entry; rw [hJ]

theorem rich_eq {n : ℕ} {J} (hJ : joinedDisk (X n).1.2 = some J) : (rich (w n) (X n)).1 =
    (callerSplit (seeded J (X n).2) (root J (w n)), callerSteps (seeded J (X n).2) (root J (w n))) := by
  unfold rich rootRecord; rw [hJ]

/-- Inside of the window, or outside. -/
theorem inWin_iff (hk : Tendsto (fun n => (X n).1.1) atTop atTop) (hw : Starts (fun n => (X n).1.1) w s) (hE : Entries X s v m) (j : ℕ) :
    (m j ∈ Ioo (startRim s).lo (startRim s).hi → ∀ᶠ n in atTop, InWin (w n) (slotAt X j n)) ∧
    (m j ∉ Ioo (startRim s).lo (startRim s).hi → ∀ᶠ n in atTop, ¬ InWin (w n) (slotAt X j n)) := by
  have hs := slot_tendsto hk hE j
  cases s with
  | none =>
    refine ⟨fun _ => .of_forall fun n q hq => (by rw [hw.none rfl n] at hq; cases hq), fun h => absurd (hE.unit j) h⟩
  | some p =>
    obtain ⟨y, h1, h2, h3⟩ := hw.some p rfl
    constructor
    · intro h
      filter_upwards [less_of hk h2 hs h.1, less_of hk hs h3 h.2] with n g1 g2 q hq
      rw [h1 n] at hq
      obtain rfl := Option.some.inj hq
      exact ⟨g1.le, g2⟩
    · intro h
      rcases lt_or_ge (m j) p.1 with h4 | h4
      · filter_upwards [less_of hk hs h2 h4] with n g1 g2
        have := g2 _ (h1 n)
        omega
      · have h5 : p.1 < m j := lt_of_le_of_ne h4 (hE.ends j).1.symm
        have h6 : p.2 < m j := by
          refine lt_of_le_of_ne (not_lt.1 fun h7 => h ⟨h5, h7⟩) (hE.ends j).2.symm
        filter_upwards [less_of hk h3 hs h6] with n g1 g2
        have := g2 _ (h1 n)
        omega

/-- The target is the first eligible entry. -/
theorem target_slot (h : Setup (fun n => (X n).1.1) (fun n => (rich (w n) (X n)).1) w s v st) (hr : ∀ᶠ n in atTop, ReadyAt X w n)
    (hE : Entries X s v m) {j₀ : ℕ} (h0 : m j₀ = sidePath v .left 0) (hf : ∀ i < j₀, m i ∉ Ioo (startRim s).lo (startRim s).hi) :
    ∀ᶠ n in atTop, slotAt X j₀ n = (rich (w n) (X n)).1.1.left + 1 := by
  have hk := h.near.size
  filter_upwards [hr, (inWin_iff hk h.starts hE j₀).1 (by rw [h0]; exact h.aim),
    (eventually_all_finset (Finset.range j₀)).2 fun i hi => (inWin_iff hk h.starts hE i).2 (hf i (Finset.mem_range.1 hi)),
    large_of hk (slot_tendsto hk hE j₀) (hE.unit j₀).1 1, hk.eventually_gt_atTop 0] with n ⟨J, t, hR⟩ g1 g2 g3 g4
  have h1 := first_slot (J := J) (w := w n) (j := j₀) g4 hR.target (fun i hi => by rw [entry_eq hR.chosen]; exact g2 i (Finset.mem_range.2 hi))
    (by rw [entry_eq hR.chosen]; exact g1) (by rw [entry_eq hR.chosen]; omega)
  rw [entry_eq hR.chosen] at h1
  rw [h1, rich_eq hR.chosen]

/-- An entry whose slot is not old is free. -/
theorem free_of (hr : ∀ᶠ n in atTop, ReadyAt X w n) {j : ℕ} (h : ∀ᶠ n in atTop, ∀ a l, l < (initialCounts (w n) (rich (w n) (X n)).1.1).get a →
    slotAt X j n ≠ place (rich (w n) (X n)).1.1 a l) : ∀ᶠ n in atTop, board (w n) (X n) j = (0, entry X n j) := by
  filter_upwards [hr, h] with n ⟨J, t, hR⟩ h1
  rw [rich_eq hR.chosen] at h1
  rw [board_free hR j fun a l hl => by rw [entry_eq hR.chosen]; exact h1 a l hl]
  unfold entry; rw [hR.chosen]

/-- An old slot lies in the window. -/
theorem place_inWin (h : Setup (fun n => (X n).1.1) (fun n => (rich (w n) (X n)).1) w s v st) : ∀ᶠ n in atTop, ∀ a l,
    l < (initialCounts (w n) (rich (w n) (X n)).1.1).get a → InWin (w n) (place (rich (w n) (X n)).1.1 a l) := by
  have hk := h.near.size
  cases s with
  | none => exact .of_forall fun n a l _ q hq => by rw [h.starts.none rfl n] at hq; cases hq
  | some p =>
    obtain ⟨y, h1, h2, h3⟩ := h.starts.some p rfl
    have hb : Tendsto (fun n => ((rich (w n) (X n)).1.1.left : ℝ) / (X n).1.1) atTop (𝓝 (sidePath v .left 0)) := h.sides .left
    filter_upwards [less_of hk h2 hb h.aim.1, less_of hk hb h3 h.aim.2] with n g1 g2 a l hl q hq
    generalize (rich (w n) (X n)).1.1 = b at hl g1 g2 ⊢
    rw [h1 n] at hq hl
    obtain rfl := Option.some.inj hq
    cases a
    · change l < b.left + 1 - max (y n).1 1 at hl
      change (y n).1 ≤ b.left - l ∧ b.left - l < (y n).2
      omega
    · change l < min b.right ((y n).2 - (b.left + 2)) at hl
      change (y n).1 ≤ b.left + 2 + l ∧ b.left + 2 + l < (y n).2
      omega

/-- An entry which a jump swallows. -/
theorem kept_of (h : Setup (fun n => (X n).1.1) (fun n => (rich (w n) (X n)).1) w s v st) (hr : ∀ᶠ n in atTop, ReadyAt X w n)
    (hE : Entries X s v m) {j i : ℕ} (hI : Inherits s v i) (hj : m j ∈ Ioo (kid s v i).2.1 (kid s v i).2.2.1) :
    ∀ᶠ n in atTop, (board (w n) (X n) j).1 = pick (rich (w n) (X n)).1 i + 1 := by
  have hk := h.near.size
  obtain ⟨t, a, hjump, hne⟩ := h.jump i
  have hneg : sideJump v (continuumSide a) t < 0 := lt_of_le_of_ne (not_lt.1 fun hp => kid_pos h.plain hjump hp hI) hne
  have h1 := kid_neg h.plain hjump hneg h.aim
  obtain ⟨h2, h3⟩ := ((h1.2 (h1.1.1 hI)).1 (m j)).1 hj
  obtain ⟨u, c, l, hB⟩ := h.near.bridge h.starts h.one h.sides h.aim h.perimeter h.plain.1 hjump hneg
  have hX := h.plain.1 (continuumSide a) t
  have hb : Tendsto (fun n => ((rich (w n) (X n)).1.1.left : ℝ) / (X n).1.1) atTop (𝓝 (sidePath v .left 0)) := h.sides .left
  have hs := slot_tendsto hk hE j
  -- the height of the slot
  obtain ⟨H, hH, hP⟩ : ∃ H : ℕ → ℕ, Tendsto (fun n => (H n : ℝ) / (X n).1.1) atTop (𝓝 (height v (continuumSide a) (m j))) ∧
      ∀ᶠ n in atTop, slotAt X j n = place (rich (w n) (X n)).1.1 a (H n) := by
    cases a
    · refine ⟨fun n => (rich (w n) (X n)).1.1.left - slotAt X j n, ?_, ?_⟩
      · have := tendsto_sub hb hs
        have h4 : 0 < sidePath v .left 0 - m j := hX.trans_lt h2
        rwa [max_eq_left h4.le] at this
      · have h4 : m j < sidePath v .left 0 := by have : 0 < sidePath v .left 0 - m j := hX.trans_lt h2
                                                 linarith
        filter_upwards [less_of hk hs hb h4] with n g1
        change _ = _ - (_ - _); omega
    · have hb2 : Tendsto (fun n => (((rich (w n) (X n)).1.1.left + 2 : ℕ) : ℝ) / (X n).1.1) atTop (𝓝 (sidePath v .left 0)) := by
        have := hb.add (tendsto_small hk 2)
        rw [add_zero] at this
        refine this.congr fun n => ?_
        push_cast; ring
      have h4 : 0 < m j - sidePath v .left 0 := hX.trans_lt h2
      refine ⟨fun n => slotAt X j n - ((rich (w n) (X n)).1.1.left + 2), ?_, ?_⟩
      · have := tendsto_sub hs hb2
        rwa [max_eq_left h4.le] at this
      · filter_upwards [less_of hk hb2 hs (by linarith)] with n g1
        change _ = _ + 2 + (_ - _); omega
  -- the rest of the side after the step
  have hc := tendsto_sub hB.length hB.child
  rw [show sideLeft v (continuumSide a) t - |sideJump v (continuumSide a) t| = sidePath v (continuumSide a) t by
    rw [abs_of_neg hneg, sideJump]; ring, max_eq_left hX] at hc
  filter_upwards [hr, hP, less_of hk hc hH h2, less_of hk hH hB.old h3, hB.step, hB.before, h.near.pick_eq h.corner.2.1 h.plain.2 i]
    with n ⟨J, t', hR⟩ g1 g2 g3 g4 ⟨d, g5, g6⟩ g7
  rw [hB.count] at g3
  rw [g7]
  have e := rich_eq (w := w) hR.chosen
  rw [e] at g1 g3 g4 g5
  have g8 := (kept_spec (callerSteps (seeded J (X n).2) (root J (w n))) (callerSplit (seeded J (X n).2) (root J (w n)))
    (initialCounts (w n) (callerSplit (seeded J (X n).2) (root J (w n)))) (st (bySize v i) n) (counts_le (w n) _) a).1
  exact board_kept hR (g3.trans_le g8) (by rw [entry_eq hR.chosen]; exact g1) g4 g5 (by rw [g6]; exact g2.le) g3

/-- **The board.** -/
theorem board_near (h : Setup (fun n => (X n).1.1) (fun n => (rich (w n) (X n)).1) w s v st) (hr : ∀ᶠ n in atTop, ReadyAt X w n)
    (hE : Entries X s v m) (j : ℕ) :
    ((limitBoard s v m j).1 = 0 ∧ (limitBoard s v m j).2 = m j ∧ ∀ᶠ n in atTop, board (w n) (X n) j = (0, entry X n j)) ∨
    ∃ i, (limitBoard s v m j).1 = i + 1 ∧ ∀ᶠ n in atTop, (board (w n) (X n) j).1 = pick (rich (w n) (X n)).1 i + 1 := by
  set S := {i | ∃ i', i = i' + 1 ∧ Inherits s v i' ∧ m j ∈ Ioo (kid s v i').2.1 (kid s v i').2.2.1} with hS
  by_cases hne : S.Nonempty
  · right
    obtain ⟨i, h1, h2, h3⟩ := Nat.sInf_mem hne
    refine ⟨i, ?_, kept_of h hr hE h2 h3⟩
    unfold limitBoard
    dsimp only
    rw [← hS, h1, ite_eq_right (Nat.succ_ne_zero _)]
  · left
    have h0 : limitBoard s v m j = (0, m j) := by
      unfold limitBoard
      dsimp only
      rw [← hS, not_nonempty_iff_eq_empty.1 hne, Nat.sInf_empty, ite_eq_left rfl]
    rw [h0]
    refine ⟨rfl, rfl, ?_⟩
    obtain ⟨j₀, t1, t2, t3⟩ := hE.target
    have hk := h.near.size
    by_cases hj : j = j₀
    · subst hj
      refine free_of hr ((target_slot h hr hE t1 t2).mono fun n hn a l _ => ?_)
      rw [hn]
      cases a
      · change _ ≠ _ - _; omega
      · change _ ≠ _ + 2 + _; omega
    · have hout : m j ∉ Ioo (startRim s).lo (startRim s).hi := by
        intro hin
        -- the entry lies inside of a jump
        obtain ⟨a, a1, a2, a3⟩ : ∃ a, 0 < height v a (m j) ∧ height v a (m j) < sidePath v a 0 ∧ height v a (m j) < room s v a := by
          have hu := hE.unit j
          have h1 := (t3 j hj .left).1
          rcases lt_or_ge (m j) (sidePath v .left 0) with h2 | h2
          · refine ⟨.left, ?_, ?_, ?_⟩
            · change 0 < _ - _; linarith
            · change _ - _ < _; linarith [hu.1]
            · change _ - _ < _ - _; linarith [hin.1]
          · have h3 : sidePath v .left 0 < m j := lt_of_le_of_ne h2 fun h4 => h1 (by change _ - _ = _; linarith)
            refine ⟨.right, ?_, ?_, ?_⟩
            · change 0 < _ - _; linarith
            · change _ - _ < _; linarith [hu.2, h.perimeter]
            · change _ - _ < _ - _; linarith [hin.2]
        obtain ⟨n, b1, b2, b3, b4⟩ := (t3 j hj a).2 a1 a2
        obtain ⟨i, rfl⟩ := (P910.bySize_spec h.corner.2.1 h.plain.2).2.2 n b1
        obtain ⟨⟨t, a'⟩, hjump⟩ := Option.isSome_iff_exists.1 b1
        have e : jumpAt v (bySize v i) = (t, a') := by simp [jumpAt, hjump]
        rw [e] at b2 b3 b4
        dsimp only at b2 b3 b4
        subst b2
        have hJ : IsJump v (t, a') := ((P142.isJumpEnumeration.2 v).1 _).2 ⟨_, hjump⟩
        rw [← P908.lowest_eq h.plain.1 a' hJ.1] at b4
        have hneg : sideJump v a' t < 0 := by
          have h5 := h.pathGood.2 _ _ hjump a'
          dsimp only at h5
          unfold sideJump; linarith
        have h6 := kid_neg h.plain hjump hneg h.aim
        have h7 : height v a' (m j) < top s v a' t := lt_min a3 b4
        exact hne ⟨i + 1, i, rfl, h6.1.2 (b3.trans h7), ((h6.2 (b3.trans h7)).1 _).2 ⟨b3, h7⟩⟩
      refine free_of hr ?_
      filter_upwards [place_inWin h, (inWin_iff hk h.starts hE j).2 hout] with n g1 g2 a l hl he
      exact g2 (by rw [he]; exact g1 a l hl)

end CriticalFK.P1230
