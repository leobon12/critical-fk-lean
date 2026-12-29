import CriticalFK.P1230Entry
import CriticalFK.P910Good

/-! P1230: a coupled root gives the data of `Near`, `Starts`, `Entries`, `ReadyAt`. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical
namespace CriticalFK.P1230
open I01 S48 S08 S07 P660 P909 P799 P658

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω} {X : ℕ → FanInput} {w : ℕ → Window}

theorem shift_eventually {P : ℕ → Prop} (o : ℕ) (h : ∀ᶠ m in atTop, P (m + o)) : ∀ᶠ n in atTop, P n := by
  rw [← map_add_atTop_eq_nat o]; exact h

/-- The record of the root is the level. -/
theorem level_read (A : NodeData X w []) (m : ℕ) : (rich (w (m + A.offset)) (X (m + A.offset))).1 = (A.level.split m, A.level.word m) ∧
    A.level.size m = (X (m + A.offset)).1.1 := by
  have h1 : startCaller (A.cap m) (X (m + A.offset)).2 (w (m + A.offset)) = A.caller m := Option.some.inj (A.reads m)
  constructor
  · rw [rich_eq (A.chosen m), A.split m, A.word m, ← h1]
  · have h2 := (A.isReroot m).1
    rw [P910.root_filling (A.reads m)] at h2
    exact h2

theorem near_of {ω : Ω} (A : NodeData X w []) (hL : Level T ω A.level) (hS : LateSmall T ω A.level) :
    Near (fun n => (X n).1.1) (fun n => (rich (w n) (X n)).1) (T.path ω) (fun j n => A.level.step j (n - A.offset)) := by
  obtain ⟨h1, h2, h3, h4, -, h5, -⟩ := hL
  constructor
  · refine tendsto_atTop.2 fun b => shift_eventually A.offset ?_
    filter_upwards [h1.eventually_ge_atTop b] with m hm
    rw [← (level_read A m).2]; exact hm
  · refine shift_eventually A.offset (.of_forall fun m => ?_)
    rw [(level_read A m).1]
    obtain ⟨c, hc⟩ := P488.run_valid (h2 m).2.2.1
    dsimp only
    rw [hc]; rfl
  · intro h hh ε hε
    refine shift_eventually A.offset ?_
    filter_upwards [h3.1 h hh ε hε] with m hm
    rw [(level_read A m).1, ← (level_read A m).2]
    exact hm
  · intro i t a hj ε hε
    have hs : ((T.step ω).piece i).isSome := h4.2.2.2.2.2.2.2.2.1 i (by change (jumpEnumeration (T.path ω) i).isSome; rw [hj]; rfl)
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 hs
    obtain ⟨j, e1, e2, e3, -⟩ := P488.piece_spec h4 hc
    obtain rfl : (t, a) = j := Option.some.inj (hj.symm.trans e1)
    refine shift_eventually A.offset ?_
    filter_upwards [h5 i c hc ε hε] with m ⟨a', g1, g2⟩
    have ha : a' = a := by
      rw [e3] at g1; revert g1; cases a' <;> cases a <;> simp [S07.toBool]
    rw [(level_read A m).1, ← (level_read A m).2, Nat.add_sub_cancel]
    rw [ha, e2] at g2
    exact g2
  · intro ε hε
    refine shift_eventually A.offset ?_
    filter_upwards [hS ε hε] with m hm e he hne
    rw [(level_read A m).1] at he ⊢
    rw [← (level_read A m).2]
    unfold sizeAt
    rw [ite_eq_left he]
    cases hP : (A.level.pieces m)[e]? with
    | none =>
      have h7 : (childPerimeters (A.level.split m) (A.level.word m))[e]? = none := by
        rw [← run_perimeters (h2 m).2.2.1, List.getElem?_map, hP]; rfl
      dsimp only
      rw [h7]
      simpa using hε
    | some P =>
      dsimp only
      rw [P488.piece_child (h2 m) hP]
      refine hm e P hP fun j c hc hε' => ?_
      obtain ⟨j', e1, -, -, e4⟩ := P488.piece_spec h4 hc
      have h8 := hne j (by change (jumpEnumeration (T.path ω) j).isSome at *; rw [show jumpEnumeration (T.path ω) j = some j' from e1]; rfl)
        (by rw [P660.jumpSize_eq (v := T.path ω) e1]; rw [e4] at hε'; exact hε')
      rwa [Nat.add_sub_cancel] at h8

variable {Φ : FanSpace T Z}

theorem starts_of {k : ℕ → ℕ} (h : Approaches Φ k w) : Starts k w Φ.start := by
  constructor
  · intro hs n
    have h1 := h.2 n
    cases hw : w n with
    | none => rfl
    | some y =>
      rw [hw] at h1
      obtain ⟨-, -, p, h2, -⟩ := h1
      rw [hs] at h2; cases h2
  · intro p hp
    have h1 : ∀ n, ∃ y : ℕ × ℕ, w n = some y ∧ |(y.1 : ℝ) / k n - p.1| < 1 / ((n : ℝ) + 1) ∧ |(y.2 : ℝ) / k n - p.2| < 1 / ((n : ℝ) + 1) := by
      intro n
      have h1 := h.2 n
      cases hw : w n with
      | none => rw [hw] at h1; have h2 : Φ.start = none := h1; rw [hp] at h2; cases h2
      | some y =>
        rw [hw] at h1
        obtain ⟨-, -, p', h2, h3, h4⟩ := h1
        obtain rfl := Option.some.inj (hp.symm.trans h2)
        exact ⟨y, rfl, h3, h4⟩
    choose y h2 h3 h4 using h1
    have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    exact ⟨y, h2, tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => (h3 n).le) h0),
      tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => (h4 n).le) h0)⟩

theorem fit_of {k : ℕ → ℕ} (h : Approaches Φ k w) (hs : ∀ p, Φ.start = some p → 0 < p.2) : ∀ᶠ n in atTop, Fit (k n) (w n) := by
  have h1 := starts_of h
  cases hst : Φ.start with
  | none =>
    filter_upwards [h.1.eventually_ge_atTop 2] with n hn
    exact ⟨hn, fun p hp => by rw [h1.none hst n] at hp; cases hp⟩
  | some p =>
    obtain ⟨y, h2, -, h4⟩ := h1.some p hst
    filter_upwards [h.1.eventually_ge_atTop 2, large_of h.1 h4 (hs p hst) 2] with n hn h5
    refine ⟨hn, fun p' hp => ?_⟩
    have h6 := h.2 n
    rw [hp] at h6
    rw [h2 n] at hp
    obtain rfl := Option.some.inj hp
    exact ⟨h6.1, h6.2.1, h5⟩

/-- The numbers of the root. -/
theorem numbers_of {z : Z} (h : ∀ ε > 0, ∀ᶠ n in atTop, ∃ J, joinedDisk (X n).1.2 = some J ∧ ∃ c, fanFrom J (X n).2 (w n) [] = some c ∧
      Numbers Φ ε (X n).1.1 (seeded J (X n).2) c z [] True) {ε : ℝ} (hε : 0 < ε) (N : ℕ) : ∀ᶠ n in atTop,
    (∃ J, joinedDisk (X n).1.2 = some J) ∧ |(rich (w n) (X n)).2.1 - Φ.marks z [] 0| < ε ∧ (∀ j ≤ N, |entry X n j - Φ.marks z [] (j + 1)| < ε) ∧
    PathNearLate ε (X n).1.1 (rich (w n) (X n)).1.1 (rich (w n) (X n)).1.2 (Φ.path z []) := by
  have hN : (0 : ℝ) < 1 / ((N : ℝ) + 2) := by positivity
  have mono : ∀ {δ k b w' v}, δ ≤ ε → PathNearLate δ k b w' v → PathNearLate ε k b w' v := by
    rintro δ k b w' v hδ ⟨⟨t, g1, g2, g3, l, g4, g5⟩, g6⟩
    exact ⟨⟨t, g1, g2.trans_le hδ, g3.trans_le hδ, l, fun s hs => ⟨(g4 s hs).1.trans_le hδ, (g4 s hs).2.trans_le hδ⟩,
      fun i c hi hc => (g5 i c hi hc).trans_le (by gcongr)⟩, g6.trans_le hδ⟩
  filter_upwards [h (min ε (1 / ((N : ℝ) + 2))) (lt_min hε hN)] with n ⟨J, hJ, c, hc, h1⟩
  obtain ⟨-, -, -, -, h2, h3, -, h4⟩ := h1
  have hf := P910.root_filling hc
  obtain rfl : startCaller J (X n).2 (w n) = c := Option.some.inj hc
  refine ⟨⟨J, hJ⟩, ?_, fun j hj => ?_, ?_⟩
  · have e : (rich (w n) (X n)).2.1 = sourceSeed (X n).2 (startCaller J (X n).2 (w n)).disk.key := by
      unfold rich rootNumbers; rw [hJ]; cases w n <;> rfl
    rw [e]; exact h2.trans_le (min_le_left _ _)
  · have h5 := h3 j (by
      have h6 : (j : ℝ) < N + 2 := by have : (j : ℝ) ≤ N := by exact_mod_cast hj
                                      linarith
      refine h6.trans_le ?_
      rw [le_one_div (by positivity) (lt_min hε hN)]
      exact min_le_right _ _)
    have e : entry X n j = targetSeed (X n).2 (startCaller J (X n).2 (w n)).poolKey j := by
      unfold entry; rw [hJ]; dsimp only; rw [root_pool]
    rw [e]
    have hb : (Φ.rim z []).birth = [] := (start_std Φ.start).1
    rw [hb] at h5
    exact h5.trans_le (min_le_left _ _)
  · have h5 := h4 trivial
    rw [rich_eq hJ]
    rw [hf] at h5
    exact mono (min_le_left _ _) h5

theorem ready_of {v : CornerPath} {st : ℕ → ℕ → ℕ} (h : Near (fun n => (X n).1.1) (fun n => (rich (w n) (X n)).1) v st)
    (hj : ∃ j, (jumpEnumeration v j).isSome) (hf : ∀ᶠ n in atTop, Fit (X n).1.1 (w n)) (hJ : ∀ᶠ n in atTop, ∃ J, joinedDisk (X n).1.2 = some J) :
    ∀ᶠ n in atTop, ReadyAt X w n := by
  obtain ⟨j, hj⟩ := hj
  filter_upwards [hf, hJ, h.sizes hj one_pos] with n h1 ⟨J, h2⟩ h3
  have h4 := h3.1
  rw [rich_eq h2] at h4
  dsimp only at h4
  cases ht : (root J (w n)).target (seeded J (X n).2) with
  | none =>
    rw [P910.steps_length, P910.trace_nil ht] at h4
    exact absurd h4 (by simp)
  | some t => exact ⟨J, t, h1.1, h1.2, h2, ht⟩

end CriticalFK.P1230
