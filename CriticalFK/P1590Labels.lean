import CriticalFK.P1590Mode

/-! P1590: slots of the labels of finite entries which converge to regular data. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped Classical
namespace CriticalFK.P1590
open I01 P564 P1193

theorem labels_of {m : EntryMode} {e : EntryExtra} (h : Reg m e) (hm : m.1 = false) :
    ∃ x : ℕ → ℝ, Labels x e.1 e.2.1 e.2.2 ∧ ∀ l, m.2.2.1 l = .inr (x l) := by
  rcases h with h | ⟨-, h | ⟨h1, h2, h3, h4, h5, h6⟩⟩
  · cases h
  · rw [hm] at h; cases h
  have key : ∀ l, ∃ y : ℝ, m.2.2.1 l = .inr y := fun l => by
    rcases h4 l with ⟨-, h⟩ | ⟨-, y, -, h⟩ <;> exact ⟨_, h⟩
  choose x hx using key
  refine ⟨x, ⟨h1, h2, h3, fun l hl => ?_, fun l hl => ?_, fun l l' hl he => h5 l l' hl (by rw [hx, hx, he]), fun a b ha hab hb => ?_⟩, hx⟩
  · rcases h4 l with ⟨-, h⟩ | ⟨h, -⟩
    · exact Sum.inr.inj ((hx l).symm.trans h)
    · rw [hl] at h; cases h
  · rcases h4 l with ⟨h, -⟩ | ⟨-, y, hy, h⟩
    · rw [hl] at h; cases h
    · rw [Sum.inr.inj ((hx l).symm.trans h)]; exact hy
  · obtain ⟨l, hl, y, hy, h⟩ := h6 a b ha hab hb
    exact ⟨l, hl, by rw [Sum.inr.inj ((hx l).symm.trans h)]; exact hy⟩

theorem slot_le (n : ℕ) (y : Unit ⊕ ℝ) : slotOf n y ≤ n := by
  cases y
  · exact le_rfl
  · exact min_le_right _ _

theorem low_nonneg (y : Unit ⊕ ℝ) : 0 ≤ lowLabel y := by
  cases y with
  | inl _ => exact zero_le_one
  | inr r =>
    unfold lowLabel; dsimp only
    split_ifs with h
    · exact h.1.le
    · exact zero_le_one

theorem labelOr_le (y : Unit ⊕ ℝ) : labelOr 0 y ≤ 1 := by
  cases y with
  | inl _ => exact zero_le_one
  | inr r =>
    unfold labelOr; dsimp only
    split_ifs with h
    · exact h.le
    · exact zero_le_one

/-- A slot on the rim away from the source: its label is between the two extreme labels. -/
theorem slot_bounds {n : ℕ} {m : EntryMode} {l : ℕ} (h0 : 0 < slotOf n (m.2.2.1 l)) (h1 : slotOf n (m.2.2.1 l) < n) :
    (entryExtra m).2.1 * n - 1 ≤ slotOf n (m.2.2.1 l) ∧ (slotOf n (m.2.2.1 l) : ℝ) ≤ (entryExtra m).2.2 * n := by
  cases hy : m.2.2.1 l with
  | inl y => rw [hy] at h1; exact absurd h1 (lt_irrefl n)
  | inr r =>
    rw [hy] at h0 h1
    have hn : (0 : ℝ) < n := by exact_mod_cast h0.trans h1
    have h2 : ⌊r * n⌋₊ < n := by
      change min _ _ < n at h1
      rcases min_lt_iff.1 h1 with h | h
      · exact h
      · exact absurd h (lt_irrefl n)
    have e : slotOf n (.inr r) = ⌊r * n⌋₊ := min_eq_left h2.le
    rw [e] at h0 ⊢
    have h3 : 1 ≤ r * n := Nat.floor_pos.1 h0
    have hr0 : 0 < r := by
      by_contra hc
      nlinarith [not_lt.1 hc]
    have hr1 : r < 1 := by
      have := (Nat.floor_lt (by positivity)).1 h2
      by_contra hc
      nlinarith [not_lt.1 hc]
    have hb1 : (entryExtra m).2.1 ≤ r := by
      refine (ciInf_le ⟨0, by rintro _ ⟨l', rfl⟩; exact low_nonneg _⟩ l).trans (le_of_eq ?_)
      rw [hy]; exact ite_eq_left ⟨hr0, hr1⟩
    have hb2 : r ≤ (entryExtra m).2.2 := by
      refine le_trans (le_of_eq ?_) (le_ciSup ⟨1, by rintro _ ⟨l', rfl⟩; exact labelOr_le _⟩ l)
      rw [hy]; exact (ite_eq_left hr1).symm
    constructor
    · have := Nat.lt_floor_add_one (r * n)
      have := mul_le_mul_of_nonneg_right hb1 hn.le
      linarith
    · exact (Nat.floor_le (by positivity)).trans (mul_le_mul_of_nonneg_right hb2 hn.le)

variable {n : ℕ → ℕ} {m' : ℕ → EntryMode} {m : EntryMode} {e : EntryExtra} {x : ℕ → ℝ}

theorem slot_in (hn : Tendsto n atTop atTop) (hm : Tendsto m' atTop (𝓝 m)) {l : ℕ} {y : ℝ} (hx : m.2.2.1 l = .inr y) (h0 : 0 < y) (h1 : y < 1) :
    Tendsto (fun j => (slotOf (n j) ((m' j).2.2.1 l) : ℝ) / n j) atTop (𝓝 y) := by
  have h2 : Tendsto (fun j => (m' j).2.2.1 l) atTop (𝓝 (.inr y)) := by
    rw [← hx]
    exact (((continuous_apply l).comp (continuous_fst.comp (continuous_snd.comp continuous_snd))).tendsto m).comp hm
  let g : Unit ⊕ ℝ → ℝ := Sum.elim (fun _ => 1) id
  have h3 : Tendsto (fun j => g ((m' j).2.2.1 l)) atTop (𝓝 y) :=
    ((continuous_const.sumElim continuous_id).tendsto (.inr y : Unit ⊕ ℝ)).comp h2
  have h4 : ∀ᶠ j in atTop, (m' j).2.2.1 l = .inr (g ((m' j).2.2.1 l)) := by
    filter_upwards [h2.eventually (isOpen_range_inr.mem_nhds ⟨y, rfl⟩)] with j ⟨r, hr⟩
    rw [← hr]; rfl
  have h5 : Tendsto (fun j => (1 : ℝ) / n j) atTop (𝓝 0) := tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hn)
  have h6 := h3.sub h5
  rw [sub_zero] at h6
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h6 h3 ?_ ?_
  all_goals
    filter_upwards [h4, h3.eventually (lt_mem_nhds h0), h3.eventually (gt_mem_nhds h1), hn.eventually_gt_atTop 0] with j g1 g2 g3 g4
    generalize g ((m' j).2.2.1 l) = r at *
    have hN : (0 : ℝ) < n j := by exact_mod_cast g4
    have h7 : ⌊r * n j⌋₊ < n j := (Nat.floor_lt (by positivity)).2 (by nlinarith)
    have e1 : slotOf (n j) ((m' j).2.2.1 l) = ⌊r * n j⌋₊ := by rw [g1]; exact min_eq_left h7.le
    rw [e1]
  · rw [le_div_iff₀ hN, sub_mul, one_div, inv_mul_cancel₀ hN.ne']
    linarith [Nat.lt_floor_add_one (r * n j)]
  · rw [div_le_iff₀ hN]
    exact Nat.floor_le (by positivity)

theorem slot_out (he : Tendsto (fun j => entryExtra (m' j)) atTop (𝓝 e)) {l : ℕ} (hl : e.1 l = false) :
    ∀ᶠ j in atTop, slotOf (n j) ((m' j).2.2.1 l) = n j := by
  have h1 : Tendsto (fun j => (entryExtra (m' j)).1 l) atTop (𝓝 (e.1 l)) := (((continuous_apply l).comp continuous_fst).tendsto e).comp he
  rw [hl, nhds_discrete, tendsto_pure] at h1
  filter_upwards [h1] with j hj
  change insideLabel ((m' j).2.2.1 l) = false at hj
  cases hy : (m' j).2.2.1 l with
  | inl _ => rfl
  | inr r =>
    rw [hy] at hj
    have h2 : 1 ≤ r := not_lt.1 (of_decide_eq_false hj)
    refine min_eq_right (Nat.le_floor ?_)
    have : (0 : ℝ) ≤ n j := Nat.cast_nonneg _
    nlinarith

/-- The number of the first label inside. -/
def firstIn (I : ℕ → Bool) : ℕ := if h : ∃ l, I l = true then Nat.find h else 0

theorem firstIn_spec {I : ℕ → Bool} {lo hi : ℝ} (hL : Labels x I lo hi) : I (firstIn I) = true ∧ ∀ l < firstIn I, I l = false := by
  have h : ∃ l, I l = true := by
    obtain ⟨l, hl, -⟩ := hL.dense lo hi le_rfl hL.lt le_rfl
    exact ⟨l, hl⟩
  unfold firstIn
  rw [dite_eq_left h]
  exact ⟨Nat.find_spec h, fun l hl => by simpa using Nat.find_min h hl⟩

theorem aim_eq (hL : Labels x e.1 e.2.1 e.2.2) (hx : ∀ l, m.2.2.1 l = .inr (x l)) (hn : Tendsto n atTop atTop) (hm : Tendsto m' atTop (𝓝 m))
    (he : Tendsto (fun j => entryExtra (m' j)) atTop (𝓝 e)) :
    ∀ᶠ j in atTop, 0 < aim (n j) (m' j) ∧ aim (n j) (m' j) < n j ∧ aim (n j) (m' j) = slotOf (n j) ((m' j).2.2.1 (firstIn e.1)) := by
  obtain ⟨h1, h2⟩ := firstIn_spec hL
  set l₀ := firstIn e.1
  have h3 := hL.mem l₀ h1
  have h0 : 0 < x l₀ := hL.low.trans_lt h3.1
  have h0' : x l₀ < 1 := h3.2.trans_le hL.high
  have h4 := slot_in hn hm (hx l₀) h0 h0'
  have h5 : ∀ᶠ j in atTop, ∀ l < l₀, slotOf (n j) ((m' j).2.2.1 l) = n j :=
    (eventually_all_finite (Set.finite_Iio l₀)).2 fun l hl => slot_out he (h2 l hl)
  filter_upwards [h4.eventually (lt_mem_nhds h0), h4.eventually (gt_mem_nhds h0'), h5, hn.eventually_gt_atTop 0] with j g1 g2 g3 g4
  have hN : (0 : ℝ) < n j := by exact_mod_cast g4
  have g5 : 0 < slotOf (n j) ((m' j).2.2.1 l₀) := by
    by_contra hc
    rw [Nat.eq_zero_of_not_pos hc] at g1; simp at g1
  have g6 : slotOf (n j) ((m' j).2.2.1 l₀) < n j := by
    rw [div_lt_one hN] at g2; exact_mod_cast g2
  have hex : ∃ l, 0 < slotOf (n j) ((m' j).2.2.1 l) ∧ slotOf (n j) ((m' j).2.2.1 l) < n j := ⟨l₀, g5, g6⟩
  have hf : Nat.find hex = l₀ := (Nat.find_eq_iff hex).2 ⟨⟨g5, g6⟩, fun l hl hc => absurd (g3 l hl) hc.2.ne⟩
  have ha : aim (n j) (m' j) = slotOf (n j) ((m' j).2.2.1 l₀) := by unfold aim; rw [dite_eq_left hex, hf]
  rw [ha]; exact ⟨g5, g6, rfl⟩

theorem split_perimeter {n : ℕ} {m : EntryMode} (h0 : 0 < aim n m) (h1 : aim n m < n) :
    (splitAt n m).perimeter = n ∧ (splitAt n m).left + 1 = aim n m := by
  simp only [splitAt, S08.SideLengths.perimeter]; omega

/-- The two sides of the split. -/
theorem split_lim (hL : Labels x e.1 e.2.1 e.2.2) (hx : ∀ l, m.2.2.1 l = .inr (x l)) (hn : Tendsto n atTop atTop) (hm : Tendsto m' atTop (𝓝 m))
    (hp : ∀ j, 0 < aim (n j) (m' j) ∧ aim (n j) (m' j) < n j ∧ aim (n j) (m' j) = slotOf (n j) ((m' j).2.2.1 (firstIn e.1))) :
    Tendsto (fun j => ((splitAt (n j) (m' j)).left : ℝ) / n j) atTop (𝓝 (x (firstIn e.1))) ∧
    Tendsto (fun j => ((splitAt (n j) (m' j)).right : ℝ) / n j) atTop (𝓝 (1 - x (firstIn e.1))) := by
  have h1 := (firstIn_spec hL).1
  have h3 := hL.mem _ h1
  have h4 := slot_in hn hm (hx (firstIn e.1)) (hL.low.trans_lt h3.1) (h3.2.trans_le hL.high)
  have h5 : Tendsto (fun j => (1 : ℝ) / n j) atTop (𝓝 0) := tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hn)
  constructor
  · have h6 := h4.sub h5
    rw [sub_zero] at h6
    refine h6.congr fun j => ?_
    have h7 := (split_perimeter (hp j).1 (hp j).2.1).2
    rw [← sub_div, ← (hp j).2.2, ← h7]; push_cast; ring
  · have h6 := ((tendsto_const_nhds (x := (1 : ℝ))).sub h4).sub h5
    rw [sub_zero] at h6
    refine h6.congr fun j => ?_
    have h7 := split_perimeter (hp j).1 (hp j).2.1
    have hN : (n j : ℝ) ≠ 0 := by have := (hp j).2.1; exact_mod_cast (by omega : n j ≠ 0)
    have h8 : ((splitAt (n j) (m' j)).right : ℝ) = n j - aim (n j) (m' j) - 1 := by
      have h9 : (splitAt (n j) (m' j)).right + 1 + aim (n j) (m' j) = n j := by
        have := h7.1; unfold S08.SideLengths.perimeter at this; omega
      have h10 : ((splitAt (n j) (m' j)).right : ℝ) + 1 + aim (n j) (m' j) = n j := by exact_mod_cast h9
      linarith
    rw [← (hp j).2.2, h8]; field_simp

end CriticalFK.P1590
