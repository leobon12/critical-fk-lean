import CriticalFK.P660Law
import CriticalFK.P1232Kid

/-! P1733: two different addresses of a fan never read the same entry: their windows on a common rim do not meet. -/
noncomputable section
open Set
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1733
open S48 S07 P660

/-- A child is a birth or its window lies in the arc which the jump cuts off. -/
theorem child_arc {R : Rim} (hR : 0 < R.rate) (v : CornerPath) (i : ℕ) (b : List ℕ) :
    R.child v i b = Rim.whole b ∨ ∃ j, jumpEnumeration v (bySize v i) = some j ∧ (R.child v i b).birth = R.birth ∧
      ∀ m ∈ Ioo (R.child v i b).lo (R.child v i b).hi, R.own m ∈ P1232.arc v j := by
  have ho : ∀ x y : ℝ, R.back x < y ↔ x < R.own y := fun x y => by rw [← own_mono hR, own_back hR.ne']
  have ho' : ∀ x y : ℝ, y < R.back x ↔ R.own y < x := fun x y => by rw [← own_mono hR, own_back hR.ne']
  unfold Rim.child
  cases hj : jumpEnumeration v (bySize v i) with
  | none => exact .inl rfl
  | some j =>
    dsimp only
    split_ifs with hs
    · exact .inl rfl
    · obtain ⟨t, a⟩ := j
      unfold Rim.pass
      cases a
      all_goals
        dsimp only
        split_ifs with hw
        · refine .inr ⟨_, rfl, rfl, fun m hm => ⟨?_, ?_⟩⟩
          · exact (ho _ _).1 ((le_max_right _ _).trans_lt hm.1)
          · exact (ho' _ _).1 (hm.2.trans_le (min_le_right _ _))
        · exact .inl rfl

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω} {Φ : FanSpace T Z} {z : Z}

theorem birth_len (a : List ℕ) : (Φ.rim z a).birth.length ≤ a.length := by
  induction a using List.reverseRecOn with
  | nil => rw [show Φ.rim z [] = startRim Φ.start from rfl, (P1232.start_std _).1]
  | append_singleton a i ih =>
    rw [rim_snoc]
    rcases P1232.child_window (Φ.rim z a) (Φ.path z a) i (a ++ [i]) with h | ⟨h, -⟩
    · rw [h]; exact le_rfl
    · rw [h, List.length_append]; omega

/-- Below `a` one reads a list born below `a`, or a smaller window of the rim of `a`. -/
theorem rim_below (a b : List ℕ) : a <+: (Φ.rim z (a ++ b)).birth ∨ ((Φ.rim z (a ++ b)).birth = (Φ.rim z a).birth ∧
    Ioo (Φ.rim z (a ++ b)).lo (Φ.rim z (a ++ b)).hi ⊆ Ioo (Φ.rim z a).lo (Φ.rim z a).hi) := by
  induction b using List.reverseRecOn with
  | nil => rw [List.append_nil]; exact .inr ⟨rfl, fun _ h => h⟩
  | append_singleton b i ih =>
    rw [← List.append_assoc, rim_snoc]
    rcases P1232.child_window (Φ.rim z (a ++ b)) (Φ.path z (a ++ b)) i (a ++ b ++ [i]) with h | ⟨h1, h2⟩
    · rw [h]; exact .inl ⟨b ++ [i], by simp [Rim.whole]⟩
    · rw [h1]
      exact ih.imp id fun h => ⟨h.1, h2.trans h.2⟩

/-- The entry which is read at `b`. -/
def entry (Φ : FanSpace T Z) (z : Z) (b : List ℕ) : List ℕ × ℕ :=
  ((Φ.rim z b).birth, firstIndex (Φ.rim z b) fun k => Φ.marks z (Φ.rim z b).birth (k + 1))

theorem script_entry (b : List ℕ) : (scriptOf Φ b z b.length).2.2 = entry Φ z b := by
  unfold scriptOf entry; simp only [List.take_length]

/-- What holds at almost every sample. -/
structure Fine (Φ : FanSpace T Z) (z : Z) : Prop where
  good : ∀ a, GoodStep T (Φ.node z a)
  aims : Aims Φ z
  gives : Gives Φ z
  inj : ∀ a, Function.Injective (bySize (Φ.path z a))

theorem entry_mem (h : Fine Φ z) (b : List ℕ) :
    Φ.marks z (entry Φ z b).1 ((entry Φ z b).2 + 1) ∈ Ioo (Φ.rim z b).lo (Φ.rim z b).hi := by
  have := (aim h.aims b b.length).1
  rwa [script_entry, List.take_length] at this

theorem split_two : ∀ {b c : List ℕ}, ¬ b <+: c → ¬ c <+: b → ∃ p i j b' c', i ≠ j ∧ b = p ++ [i] ++ b' ∧ c = p ++ [j] ++ c'
  | [], c, h, _ => absurd (List.nil_prefix) h
  | _ :: _, [], _, h => absurd (List.nil_prefix) h
  | i :: b, j :: c, h, h' => by
    by_cases hij : i = j
    · subst hij
      obtain ⟨p, k, l, b', c', h1, h2, h3⟩ := split_two (b := b) (c := c) (fun hp => h (List.cons_prefix_cons.2 ⟨rfl, hp⟩))
        fun hp => h' (List.cons_prefix_cons.2 ⟨rfl, hp⟩)
      exact ⟨i :: p, k, l, b', c', h1, by rw [h2]; simp, by rw [h3]; simp⟩
    · exact ⟨[], i, j, b, c, hij, by simp, by simp⟩

theorem entry_ne_above (hw : ∀ w, Φ.start = some w → 0 ≤ w.1 ∧ w.1 < w.2 ∧ w.2 ≤ 1) (h : Fine Φ z) {b c : List ℕ} (hp : c <+: b) (hne : c ≠ b) :
    entry Φ z c ≠ entry Φ z b := by
  intro he
  have hl : c.length < b.length := lt_of_le_of_ne hp.length_le fun e => hne (hp.eq_of_length e)
  have hc : b.take c.length = c := (List.prefix_iff_eq_take.1 hp).symm
  have hs := (state hw (a := b) (z := z) (d := b.length) le_rfl (fun j _ => h.good _) h.aims b.length le_rfl).old c.length hl
  have e1 : (scriptOf Φ b z c.length).2.2 = entry Φ z c := by unfold scriptOf entry; simp only [hc]
  rw [e1, he, List.take_length] at hs
  exact hs rfl (entry_mem h b)

theorem entry_ne (hw : ∀ w, Φ.start = some w → 0 ≤ w.1 ∧ w.1 < w.2 ∧ w.2 ≤ 1) (h : Fine Φ z) {b c : List ℕ} (hne : c ≠ b) :
    entry Φ z c ≠ entry Φ z b := by
  by_cases h1 : c <+: b
  · exact entry_ne_above hw h h1 hne
  by_cases h2 : b <+: c
  · exact (entry_ne_above hw h h2 hne.symm).symm
  obtain ⟨p, i, j, c', b', hij, rfl, rfl⟩ := split_two h1 h2
  intro he
  have hB := congrArg Prod.fst he
  have mb := entry_mem h (p ++ [j] ++ b')
  have mc := entry_mem h (p ++ [i] ++ c')
  rw [he] at mc
  change (Φ.rim z (p ++ [i] ++ c')).birth = (Φ.rim z (p ++ [j] ++ b')).birth at hB
  have hlen := birth_len (Φ := Φ) (z := z) p
  have hR : 0 < (Φ.rim z p).rate := by
    have := (state hw (a := p) (z := z) (d := p.length) le_rfl (fun j _ => h.good _) h.aims p.length le_rfl).rate
    rwa [List.take_length] at this
  have key : ∀ k c, (p ++ [k] <+: (Φ.rim z (p ++ [k] ++ c)).birth) ∨ ∃ q, jumpEnumeration (Φ.path z p) (bySize (Φ.path z p) k) = some q ∧
      (Φ.rim z (p ++ [k] ++ c)).birth = (Φ.rim z p).birth ∧ ∀ m ∈ Ioo (Φ.rim z (p ++ [k] ++ c)).lo (Φ.rim z (p ++ [k] ++ c)).hi,
        (Φ.rim z p).own m ∈ P1232.arc (Φ.path z p) q := fun k c => by
    rcases rim_below (Φ := Φ) (z := z) (p ++ [k]) c with h3 | ⟨h3, h4⟩
    · exact .inl h3
    · have e := rim_snoc Φ z p k
      rcases child_arc hR (Φ.path z p) k (p ++ [k]) with h5 | ⟨q, h5, h6, h7⟩
      · left; rw [h3, e, h5]; exact List.prefix_rfl
      · right; rw [← e] at h6 h7; exact ⟨q, h5, h3.trans h6, fun m hm => h7 m (h4 hm)⟩
  have hno : ∀ k, ¬ p ++ [k] <+: (Φ.rim z p).birth := fun k hk => by
    have := hk.length_le; rw [List.length_append, List.length_singleton] at this; omega
  rcases key i c' with h3 | ⟨q, h3, h4, h5⟩ <;> rcases key j b' with h6 | ⟨q', h6, h7, h8⟩
  · rw [← hB] at h6
    have e := (List.prefix_of_prefix_length_le h3 h6 (by simp)).eq_of_length (by simp)
    exact hij (by simpa using e)
  · rw [hB, h7] at h3; exact hno _ h3
  · rw [← hB, h4] at h6; exact hno _ h6
  · refine P1232.arc_disjoint (h.good p).2.1.1 (fun e => hij (h.inj p ?_)) (h5 _ mc) (h8 _ mb)
    subst e
    exact (P142.isJumpEnumeration.2 (Φ.path z p)).2 _ _ q h3 h6

end CriticalFK.P1733
