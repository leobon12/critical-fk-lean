import CriticalFK.P1232Kid
import CriticalFK.P1232Kept
import CriticalFK.P1232Order
import CriticalFK.P33LLT

/-! P1232: one sample of the linked coupling. The children of the finite roots exist, stand at their rank, and keep the same entries as in the limit. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1232
open I01 S08 S48 P656 P658 P842 P909

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω}

/-- Everything which is used of one sample. -/
structure Setup (Φ : FanSpace T Z) (M : Master T) (d : ℕ) (X : ℕ → FanInput) (w : ℕ → Window) (z : Z) (A : ℕ → Tapes) (ν : ℕ → M.N) : Prop where
  root : RootMatch Φ X w z
  good : ∀ n, GoodSeeds (X n).2 ∧ (∀ i, GoodSeeds (rawTapes (w n) (X n, A n) i)) ∧
    ∀ i, P657.DenseSeeds (childTapes (w n) (X n) (rawTapes (w n) (X n, A n)) i)
  sub : ∀ i, Sub Φ z i (M.node (kidStart Φ.start (Φ.path z []) i) (ν i), M.marks (ν i))
  ends : ∀ i j, M.marks (ν i) [] (j + 1) ≠ (kidStart Φ.start (Φ.path z []) i).2.1 ∧
    M.marks (ν i) [] (j + 1) ≠ (kidStart Φ.start (Φ.path z []) i).2.2
  child : ∀ i, ∀ ε > 0, ∀ᶠ n in atTop, ChildNear (M.fan (kidStart Φ.start (Φ.path z []) i))
    (P799.windows (w n) (rich (w n) (X n)).1 (pick (rich (w n) (X n)).1 i)) d ε
    ((output (w n) (X n, A n)).2 (pick (rich (w n) (X n)).1 i)) (ν i)
  plain : ∀ a, P908.Plain (Φ.path z a)
  reg : Regular Φ z
  turn : ∀ j, Φ.marks z [] 0 + Φ.marks z [] (j + 1) ≠ 1
  edge : ∀ j, Φ.marks z [] (j + 1) ≠ (startRim Φ.start).lo ∧ Φ.marks z [] (j + 1) ≠ (startRim Φ.start).hi
  fits : ∀ n : ℕ, Fits Φ (1 / ((n : ℝ) + 1)) (X n).1.1 (w n)

variable {Φ : FanSpace T Z} {M : Master T} {d : ℕ} {X : ℕ → FanInput} {w : ℕ → Window} {z : Z} {A : ℕ → Tapes} {ν : ℕ → M.N}

theorem rich_eq {x : FanInput} {J : JoinedDisk x.1.1 x.1.2} (hJ : joinedDisk x.1.2 = some J) (w : Window) :
    rich w x = ((callerSplit (seeded J x.2) (startCaller J x.2 w), callerSteps (seeded J x.2) (startCaller J x.2 w)),
      sourceSeed x.2 J.interior.key, board w x) := by
  unfold rich rootRecord rootNumbers
  rw [hJ]

theorem numbers_eq {x : FanInput} {J : JoinedDisk x.1.1 x.1.2} (hJ : joinedDisk x.1.2 = some J) :
    rootNumbers x = (sourceSeed x.2 J.interior.key, targetSeed x.2 J.interior.key) := by
  unfold rootNumbers
  rw [hJ]

/-- The jump of rank `i`. -/
theorem Setup.jump (h : Setup Φ M d X w z A ν) (i : ℕ) : ∃ j, S07.jumpEnumeration (Φ.path z []) (bySize (Φ.path z []) i) = some j ∧ 0 < j.1 ∧
    S07.sideJump (Φ.path z []) j.2 j.1 ≠ 0 ∧ S07.jumpSize (Φ.path z []) (bySize (Φ.path z []) i) = |S07.sideJump (Φ.path z []) j.2 j.1| := by
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 ((h.reg.2.2.2.2.2 []).2.1 i)
  have := ((P142.isJumpEnumeration.2 (Φ.path z [])).1 j).2 ⟨_, hj⟩
  exact ⟨j, hj, this.1, this.2.2, P660.jumpSize_eq hj⟩

theorem Setup.size_pos (h : Setup Φ M d X w z A ν) (i : ℕ) : 0 < S07.jumpSize (Φ.path z []) (bySize (Φ.path z []) i) := by
  obtain ⟨j, -, -, h1, h2⟩ := h.jump i
  rw [h2]; exact abs_pos.2 h1

theorem Setup.inj (h : Setup Φ M d X w z A ν) : Function.Injective (bySize (Φ.path z [])) := (h.reg.2.2.2.2.2 []).1

theorem Setup.pick_ne (h : Setup Φ M d X w z A ν) {i i' : ℕ} (hi : i ≠ i') :
    ∀ᶠ n in atTop, pick (rich (w n) (X n)).1 i ≠ pick (rich (w n) (X n)).1 i' := by
  have hne : S07.jumpSize (Φ.path z []) (bySize (Φ.path z []) i) ≠ S07.jumpSize (Φ.path z []) (bySize (Φ.path z []) i') := fun e =>
    hi (h.inj ((h.plain []).2.1 _ _ ((h.reg.2.2.2.2.2 []).2.1 i) ((h.reg.2.2.2.2.2 []).2.1 i') e))
  have hd := abs_pos.2 (sub_ne_zero.2 hne)
  filter_upwards [h.root.step i _ (half_pos hd), h.root.step i' _ (half_pos hd)] with n h1 h2 he
  have h3 := h1.2.1
  have h4 := h2.2.1
  rw [he] at h3
  have := abs_sub_le (S07.jumpSize (Φ.path z []) (bySize (Φ.path z []) i))
    ((sizeAt (rich (w n) (X n)).1 (pick (rich (w n) (X n)).1 i') : ℝ) / (X n).1.1) (S07.jumpSize (Φ.path z []) (bySize (Φ.path z []) i'))
  rw [abs_sub_comm] at h3
  linarith

/-- The limit entry `j` lies in the window of the child `i`. -/
def In (Φ : FanSpace T Z) (z : Z) (i j : ℕ) : Prop := Φ.marks z [] (j + 1) ∈ Ioo (kidRim Φ z i).lo (kidRim Φ z i).hi

/-- **Same entries**: the child of rank `i` keeps the entry `j` as in the limit. -/
theorem Setup.kept_iff (h : Setup Φ M d X w z A ν) {i : ℕ} (hb : (kidRim Φ z i).birth = []) (j : ℕ) :
    ∀ᶠ n in atTop, ∀ J, joinedDisk (X n).1.2 = some J → ∀ ev,
      (callerTrace (seeded J (X n).2) (startCaller J (X n).2 (w n)))[pick (rich (w n) (X n)).1 i]? = some ev →
      (Kept J (X n).2 (w n) ev j ↔ In Φ z i j) := by
  rcases board_limit (h.plain []) h.inj j with ⟨h1, -, h2⟩ | ⟨i0, h1, h2⟩
  · filter_upwards [h.root.board j, h.root.fit] with n hn hf J hJ ev hev
    have h3 : (board (w n) (X n) j).1 = 0 := by
      rcases hn with ⟨-, h3⟩ | ⟨i', h3, -⟩
      · exact h3
      · rw [h1] at h3; omega
    rcases board_finite hJ (by have := hf.1; omega) (w n) j with ⟨-, -, h4⟩ | ⟨i', h4, -⟩
    · exact iff_of_false (h4 _ _ hev) (h2 i hb)
    · omega
  · have hd : ∀ᶠ n in atTop, (pick (rich (w n) (X n)).1 i = pick (rich (w n) (X n)).1 i0 ↔ i = i0) := by
      by_cases hi : i = i0
      · subst hi; exact .of_forall fun _ => Iff.rfl.trans (by simp)
      · filter_upwards [h.pick_ne hi] with n hn; exact iff_of_false hn hi
    filter_upwards [h.root.board j, h.root.fit, hd] with n hn hf hd J hJ ev hev
    have h3 : (board (w n) (X n) j).1 = pick (rich (w n) (X n)).1 i0 + 1 := by
      rcases hn with ⟨h3, -⟩ | ⟨i', h3, h4⟩
      · rw [h1] at h3; omega
      · rw [h1] at h3
        obtain rfl : i0 = i' := by omega
        exact h4
    rcases board_finite hJ (by have := hf.1; omega) (w n) j with ⟨h4, -, -⟩ | ⟨i', h4, h5⟩
    · omega
    · obtain rfl : i' = pick (rich (w n) (X n)).1 i0 := by omega
      rw [h5 _ _ hev, hd, ← h2 i]
      exact ⟨fun h => h.2, fun h => ⟨hb, h⟩⟩

theorem peeling_top : Tendsto (fun n : ℕ => F05.peelingTime (n : ℝ)) atTop atTop := by
  exact P33.tendsto_peelingTime.comp tendsto_natCast_atTop_atTop

/-- **The caller at `[i]`** is the detached disk of rank `i`. -/
theorem Setup.at_child (h : Setup Φ M d X w z A ν) (i : ℕ) :
    ∀ᶠ n in atTop, 0 < sizeAt (rich (w n) (X n)).1 (pick (rich (w n) (X n)).1 i) ∧ ∀ J, joinedDisk (X n).1.2 = some J → ∃ ev,
      (callerTrace (seeded J (X n).2) (startCaller J (X n).2 (w n)))[pick (rich (w n) (X n)).1 i]? = some ev ∧
      ev.child.filling.1 = sizeAt (rich (w n) (X n)).1 (pick (rich (w n) (X n)).1 i) ∧
      (callerChildren (seeded J (X n).2) (startCaller J (X n).2 (w n)))[i]? = some (detachedCaller (seeded J (X n).2) (startCaller J (X n).2 (w n)) ev) := by
  obtain ⟨j, hj, ht, -, -⟩ := h.jump i
  have hs := h.size_pos i
  have ht' : (0 : ℝ) < j.1 := ht
  have hpt : Tendsto (fun n => 1 / F05.peelingTime ((X n).1.1 : ℝ)) atTop (𝓝 0) := by
    have := (peeling_top.comp h.root.size).inv_tendsto_atTop
    exact this.congr fun n => (one_div _).symm
  filter_upwards [h.root.step i _ (half_pos ht'), h.root.step i _ (half_pos hs), h.root.path _ (half_pos hs), h.root.fit,
    hpt.eventually_lt_const (half_pos ht')] with n h1 h2 h3 h4 h5
  have hk : 0 < (X n).1.1 := by have := h4.1; omega
  have hk' : (0 : ℝ) < (X n).1.1 := by exact_mod_cast hk
  have hp : 0 < pick (rich (w n) (X n)).1 i := by
    rw [Nat.pos_iff_ne_zero]
    intro h0
    obtain ⟨j', hj', s, c, -, -, -, -, h6, -⟩ := h1.2.2.2.2
    obtain rfl := Option.some.inj (hj.symm.trans hj')
    rw [h0] at h6
    unfold stepTime at h6
    rw [Nat.cast_zero, zero_add, abs_lt] at h6
    linarith [h6.1]
  have hr := P910.rest_small (half_pos hs) hk h3
  have hz : S07.jumpSize (Φ.path z []) (bySize (Φ.path z []) i) / 2 * (X n).1.1 < sizeAt (rich (w n) (X n)).1 (pick (rich (w n) (X n)).1 i) := by
    have := (abs_lt.1 h2.2.1).1
    rw [← lt_div_iff₀ hk']; linarith
  refine ⟨by have : (0 : ℝ) < sizeAt (rich (w n) (X n)).1 (pick (rich (w n) (X n)).1 i) := lt_trans (by positivity) hz
             exact_mod_cast this, fun J hJ => ?_⟩
  have hl := h1.1
  have hrz := hr.trans hz
  rw [rich_eq hJ] at hp hl hrz ⊢
  dsimp only at hp hl hrz ⊢
  have hT : ((startCaller J (X n).2 (w n)).target (seeded J (X n).2)).isSome := by
    rw [Option.isSome_iff_ne_none]
    intro h0
    rw [P910.steps_length, P910.trace_nil h0] at hl
    simp at hl
  exact child_at hT hp (by exact_mod_cast hrz)

end CriticalFK.P1232
#print axioms CriticalFK.P1232.Setup.at_child
#print axioms CriticalFK.P1232.Setup.kept_iff
