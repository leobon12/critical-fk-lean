import CriticalFK.P1232Limit
import CriticalFK.P660Track

/-! P1232: the window which a child of the root inherits, and generic counting of kept entries. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1232
open S48 S07 P658 P909

theorem nth_transfer {p q : ℕ → Prop} {N : ℕ} (h : ∀ j ≤ N, (p j ↔ q j)) (hp : p N) : Nat.nth q (Nat.count p N) = N := by
  have h1 : Nat.count p N = Nat.count q N := by
    rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
    congr 1
    exact Finset.filter_congr fun j hj => h j (Finset.mem_range.1 hj).le
  rw [h1]
  exact Nat.nth_count ((h N le_rfl).1 hp)

/-- The positions which are cut off by the jump `j`. -/
def arc (v : CornerPath) (j : ℝ≥0 × Side) : Set ℝ :=
  match j.2 with
  | .left => Ioo (sidePath v .left 0 - lowest v .left j.1) (sidePath v .left 0 - sidePath v .left j.1)
  | .right => Ioo (sidePath v .left 0 + sidePath v .right j.1) (sidePath v .left 0 + lowest v .right j.1)

theorem lowest_le {v : CornerPath} (hv : ∀ a t, 0 ≤ sidePath v a t) (a : Side) {s t : ℝ≥0} (h : s < t) : lowest v a t ≤ sidePath v a s :=
  csInf_le ⟨0, by rintro _ ⟨u, -, rfl⟩; exact hv a u⟩ ⟨s, h, rfl⟩

theorem arc_disjoint {v : CornerPath} (hv : ∀ a t, 0 ≤ sidePath v a t) {j j' : ℝ≥0 × Side} (h : j ≠ j') {m : ℝ} (h1 : m ∈ arc v j) : m ∉ arc v j' := by
  intro h2
  obtain ⟨t, a⟩ := j
  obtain ⟨t', a'⟩ := j'
  cases a <;> cases a' <;> simp only [arc, mem_Ioo] at h1 h2
  · rcases lt_trichotomy t t' with ht | rfl | ht
    · have := lowest_le hv .left ht; linarith [h1.1, h1.2, h2.1, h2.2]
    · exact h rfl
    · have := lowest_le hv .left ht; linarith [h1.1, h1.2, h2.1, h2.2]
  · have := hv .left t; have := hv .right t'; linarith [h1.2, h2.1]
  · have := hv .left t'; have := hv .right t; linarith [h1.1, h2.2]
  · rcases lt_trichotomy t t' with ht | rfl | ht
    · have := lowest_le hv .right ht; linarith [h1.1, h1.2, h2.1, h2.2]
    · exact h rfl
    · have := lowest_le hv .right ht; linarith [h1.1, h1.2, h2.1, h2.2]

theorem start_std (s : Option (ℝ × ℝ)) : (startRim s).birth = [] ∧ (startRim s).origin = 0 ∧ (startRim s).rate = 1 := by
  cases s <;> exact ⟨rfl, rfl, rfl⟩

/-- A child either is a birth or keeps a smaller window. -/
theorem child_window (R : Rim) (v : CornerPath) (i : ℕ) (b : List ℕ) :
    R.child v i b = Rim.whole b ∨ ((R.child v i b).birth = R.birth ∧
      Ioo (R.child v i b).lo (R.child v i b).hi ⊆ Ioo R.lo R.hi) := by
  unfold Rim.child
  split
  · exact .inl rfl
  · split_ifs
    · exact .inl rfl
    · unfold Rim.pass; dsimp only; split_ifs
      · exact .inr ⟨rfl, fun m hm => ⟨(le_max_left _ _).trans_lt hm.1, hm.2.trans_le (min_le_left _ _)⟩⟩
      · exact .inl rfl

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω} {Φ : FanSpace T Z} {z : Z} {i : ℕ}

theorem kid_shape (hb : (kidRim Φ z i).birth = []) : ∃ j, jumpEnumeration (Φ.path z []) (bySize (Φ.path z []) i) = some j ∧
    sideJump (Φ.path z []) j.2 j.1 ≤ 0 ∧ (kidRim Φ z i).origin = P660.pinch (Φ.path z []) j ∧
    (kidRim Φ z i).rate = 1 / |sideJump (Φ.path z []) j.2 j.1| ∧
    Ioo (kidRim Φ z i).lo (kidRim Φ z i).hi ⊆ Ioo (startRim Φ.start).lo (startRim Φ.start).hi ∧
    Ioo (kidRim Φ z i).lo (kidRim Φ z i).hi ⊆ arc (Φ.path z []) j := by
  obtain ⟨h0, h1, h2⟩ := start_std Φ.start
  have hback : ∀ q, (startRim Φ.start).back q = q := fun q => by unfold Rim.back; rw [h1, h2]; simp
  have e : kidRim Φ z i = (startRim Φ.start).child (Φ.path z []) i [i] := rfl
  rw [e] at hb ⊢
  unfold Rim.child at hb ⊢
  cases hj : jumpEnumeration (Φ.path z []) (bySize (Φ.path z []) i) with
  | none => rw [hj] at hb; exact absurd hb (by simp [Rim.whole])
  | some j =>
    rw [hj] at hb
    dsimp only at hb ⊢
    split_ifs at hb ⊢ with hs
    · exact absurd hb (by simp [Rim.whole])
    · refine ⟨j, rfl, not_lt.1 hs, ?_⟩
      obtain ⟨t, a⟩ := j
      unfold Rim.pass at hb ⊢
      simp only [hback] at hb ⊢
      cases a
      · dsimp only at hb ⊢
        split_ifs at hb ⊢ with hw
        · exact ⟨rfl, by rw [h2], fun m hm => ⟨(le_max_left _ _).trans_lt hm.1, hm.2.trans_le (min_le_left _ _)⟩,
            fun m hm => ⟨(le_max_right _ _).trans_lt hm.1, hm.2.trans_le (min_le_right _ _)⟩⟩
        · exact absurd hb (by simp [Rim.whole])
      · dsimp only at hb ⊢
        split_ifs at hb ⊢ with hw
        · exact ⟨rfl, by rw [h2], fun m hm => ⟨(le_max_left _ _).trans_lt hm.1, hm.2.trans_le (min_le_left _ _)⟩,
            fun m hm => ⟨(le_max_right _ _).trans_lt hm.1, hm.2.trans_le (min_le_right _ _)⟩⟩
        · exact absurd hb (by simp [Rim.whole])

/-- Windows of different children do not meet. -/
theorem kid_disjoint (hp : ∀ a t, 0 ≤ sidePath (Φ.path z []) a t) (hinj : Function.Injective (bySize (Φ.path z []))) {i i' : ℕ}
    (hb : (kidRim Φ z i).birth = []) (hb' : (kidRim Φ z i').birth = []) {m : ℝ} (h : m ∈ Ioo (kidRim Φ z i).lo (kidRim Φ z i).hi)
    (h' : m ∈ Ioo (kidRim Φ z i').lo (kidRim Φ z i').hi) : i = i' := by
  obtain ⟨j, hj, -, -, -, -, h1⟩ := kid_shape hb
  obtain ⟨j', hj', -, -, -, -, h2⟩ := kid_shape hb'
  by_contra hne
  refine arc_disjoint hp (fun e => hne (hinj ?_)) (h1 h) (h2 h')
  subst e
  exact (P142.isJumpEnumeration.2 (Φ.path z [])).2 _ _ j hj hj'

theorem kid_below (b : List ℕ) (hb : (Φ.rim z (i :: b)).birth = []) :
    (kidRim Φ z i).birth = [] ∧ Ioo (Φ.rim z (i :: b)).lo (Φ.rim z (i :: b)).hi ⊆ Ioo (kidRim Φ z i).lo (kidRim Φ z i).hi := by
  induction b using List.reverseRecOn with
  | nil => exact ⟨hb, fun _ h => h⟩
  | append_singleton b j ih =>
    have e : Φ.rim z (i :: (b ++ [j])) = (Φ.rim z (i :: b)).child (Φ.path z (i :: b)) j (i :: (b ++ [j])) := by
      have := P660.rim_snoc Φ z (i :: b) j
      simpa only [List.cons_append] using this
    rw [e] at hb ⊢
    rcases child_window (Φ.rim z (i :: b)) (Φ.path z (i :: b)) j (i :: (b ++ [j])) with h | ⟨h1, h2⟩
    · rw [h] at hb; exact absurd hb (by simp [Rim.whole])
    · rw [h1] at hb
      obtain ⟨h3, h4⟩ := ih hb
      exact ⟨h3, h2.trans h4⟩

/-- What the rich record of the limit says about an entry. -/
theorem board_limit (hp : P908.Plain (Φ.path z [])) (hinj : Function.Injective (bySize (Φ.path z []))) (j : ℕ) :
    (((limitRich Φ z).2.2 j).1 = 0 ∧ ((limitRich Φ z).2.2 j).2 = Φ.marks z [] (j + 1) ∧
      ∀ i, (kidRim Φ z i).birth = [] → Φ.marks z [] (j + 1) ∉ Ioo (kidRim Φ z i).lo (kidRim Φ z i).hi) ∨
    ∃ i, ((limitRich Φ z).2.2 j).1 = i + 1 ∧ ∀ i', ((kidRim Φ z i').birth = [] ∧
      Φ.marks z [] (j + 1) ∈ Ioo (kidRim Φ z i').lo (kidRim Φ z i').hi) ↔ i' = i := by
  set S := {e | ∃ i', e = i' + 1 ∧ Inherits Φ.start (Φ.path z []) i' ∧
    Φ.marks z [] (j + 1) ∈ Ioo (kid Φ.start (Φ.path z []) i').2.1 (kid Φ.start (Φ.path z []) i').2.2.1} with hS
  have e : (limitRich Φ z).2.2 j = if sInf S = 0 then (0, Φ.marks z [] (j + 1)) else (sInf S, 0) := rfl
  have hmem : ∀ i', i' + 1 ∈ S ↔ (kidRim Φ z i').birth = [] ∧ Φ.marks z [] (j + 1) ∈ Ioo (kidRim Φ z i').lo (kidRim Φ z i').hi := by
    intro i'
    rw [hS, mem_ofPred_eq]
    constructor
    · rintro ⟨i, hi, h1, h2⟩
      obtain rfl : i' = i := by omega
      rw [kid_eq hp] at h2
      exact ⟨(inherits_iff hp _).1 h1, h2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨i', rfl, (inherits_iff hp _).2 h1, ?_⟩
      rw [kid_eq hp]; exact h2
  by_cases hn : S.Nonempty
  · obtain ⟨i, hi, h1, h2⟩ := Nat.sInf_mem hn
    have h3 := (hmem i).1 (hi ▸ Nat.sInf_mem hn)
    refine .inr ⟨i, ?_, fun i' => ⟨fun h => kid_disjoint hp.1 hinj h.1 h3.1 h.2 h3.2, fun h => h ▸ h3⟩⟩
    rw [e, ite_eq_right (by omega)]; exact hi
  · have h0 : sInf S = 0 := by rw [not_nonempty_iff_eq_empty.1 hn]; exact Nat.sInf_empty
    refine .inl ⟨by rw [e, ite_eq_left h0], by rw [e, ite_eq_left h0], fun i hi h => hn ⟨i + 1, (hmem i).2 ⟨hi, h⟩⟩⟩

end CriticalFK.P1232
#print axioms CriticalFK.P1232.board_limit
#print axioms CriticalFK.P1232.kid_below
