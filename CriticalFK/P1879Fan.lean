import CriticalFK.P1691Pair
import CriticalFK.P661Marks

/-! P1879, limit part 1: in a limit fan no entry of a list lies at an end of the window which a later disk keeps of the
rim on which the list was born. So each entry has two neighbours in the list which are on the same side of the ends. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical NNReal ENNReal
namespace CriticalFK.P1879
open S48 S07 P660 P1691

/-- The two ends of the arc which a jump cuts off. -/
def ends (v : CornerPath) (j : ℝ≥0 × Side) : ℝ × ℝ :=
  match j.2 with
  | .left => (sidePath v .left 0 - lowest v .left j.1, sidePath v .left 0 - sidePath v .left j.1)
  | .right => (sidePath v .left 0 + sidePath v .right j.1, sidePath v .left 0 + lowest v .right j.1)

theorem arc_eq (v : CornerPath) (j : ℝ≥0 × Side) : P1232.arc v j = Ioo (ends v j).1 (ends v j).2 := by
  obtain ⟨t, a⟩ := j
  cases a <;> rfl

/-- The window of a child which goes on with the list. -/
theorem child_ends {R : Rim} {v : CornerPath} {i : ℕ} {b : List ℕ} (hb : (R.child v i b).birth ≠ b) :
    ∃ j, jumpEnumeration v (bySize v i) = some j ∧ (R.child v i b).birth = R.birth ∧
      (R.child v i b).lo = max R.lo (R.back (ends v j).1) ∧ (R.child v i b).hi = min R.hi (R.back (ends v j).2) ∧
      (R.child v i b).lo < (R.child v i b).hi := by
  unfold Rim.child at hb ⊢
  cases hj : jumpEnumeration v (bySize v i) with
  | none => rw [hj] at hb; exact absurd rfl hb
  | some j =>
    rw [hj] at hb
    dsimp only at hb ⊢
    refine ⟨j, rfl, ?_⟩
    split_ifs at hb ⊢ with hs
    · exact absurd rfl hb
    · obtain ⟨t, a⟩ := j
      unfold Rim.pass at hb ⊢
      cases a
      all_goals
        dsimp only at hb ⊢
        split_ifs at hb ⊢ with hw
        · exact ⟨rfl, rfl, rfl, hw⟩
        · exact absurd rfl hb

/-- The place of the target is not an end of an arc. -/
theorem target_ends {v : CornerPath} (hv : CornerRegular v) {j : ℝ≥0 × Side} (hj : IsJump v j) :
    (ends v j).1 ≠ sidePath v .left 0 ∧ (ends v j).2 ≠ sidePath v .left 0 := by
  obtain ⟨t, a⟩ := j
  obtain ⟨d, hd, h⟩ := P165.away_of_regular hv a t hj.2.1
  have h1 : 0 < sidePath v a t := hd.trans_le (h t le_rfl)
  have h2 : 0 < lowest v a t := by
    refine hd.trans_le (le_csInf ⟨_, 0, hj.1, rfl⟩ ?_)
    rintro _ ⟨s, hs, rfl⟩
    exact h s (le_of_lt hs)
  cases a <;> constructor <;> simp only [ends] <;> intro he <;> linarith

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω} {Φ : FanSpace T Z} {z : Z}

/-- An entry which is strictly inside of the old window is not at an end of the arc of a child. -/
theorem inner_ends (h : Tame Φ z) (h0 : Φ.start = none) {a : List ℕ} {i : ℕ}
    (hi : P661.entryAt Φ z a i ∈ Ioo (Φ.rim z a).lo (Φ.rim z a).hi) {k : ℕ} {j : ℝ≥0 × Side}
    (hj : jumpEnumeration (Φ.path z a) (bySize (Φ.path z a) k) = some j) (hne : (ends (Φ.path z a) j).1 < (ends (Φ.path z a) j).2) :
    (Φ.rim z a).own (P661.entryAt Φ z a i) ≠ (ends (Φ.path z a) j).1 ∧
      (Φ.rim z a).own (P661.entryAt Φ z a i) ≠ (ends (Φ.path z a) j).2 := by
  obtain ⟨hr, hb, -⟩ := h.state h0 a
  by_cases hl : i = P660.firstIndex (Φ.rim z a) (fun k => P661.entryAt Φ z a k)
  · obtain ⟨u, ⟨n, h1, h2, h3⟩, h4⟩ := h.aims a
    have h12 : P661.entryAt Φ z a n ∈ Ioo (Φ.rim z a).lo (Φ.rim z a).hi := by rw [← h1] at h2; exact h2
    have hn : n = i := (P908.firstIndex_eq h12 h3).symm.trans hl.symm
    have e : (Φ.rim z a).own (P661.entryAt Φ z a i) = sidePath (Φ.path z a) .left 0 := by
      rw [h4, ← h1, ← hn]; rfl
    rw [e]
    have hJ : IsJump (Φ.path z a) j := ((P142.isJumpEnumeration.2 _).1 j).2 ⟨_, hj⟩
    obtain ⟨g1, g2⟩ := target_ends (h.good a).1.2.2.1.1 hJ
    exact ⟨g1.symm, g2.symm⟩
  · obtain ⟨k', g1, g2⟩ := h.next h0 ⟨hi, hl⟩
    have hbirth : (Φ.rim z (a ++ [k'])).birth = (Φ.rim z a).birth := by
      rw [rim_snoc] at g1 ⊢
      rcases P1232.child_window (Φ.rim z a) (Φ.path z a) k' (a ++ [k']) with h3 | ⟨h3, -⟩
      · rw [h3] at g1; exact absurd rfl g1
      · exact h3
    have e : P661.entryAt Φ z (a ++ [k']) i = P661.entryAt Φ z a i := by unfold P661.entryAt; rw [hbirth]
    have g2 : P661.entryAt Φ z (a ++ [k']) i ∈ Ioo (Φ.rim z (a ++ [k'])).lo (Φ.rim z (a ++ [k'])).hi := g2
    rw [e, rim_snoc] at g2
    rw [rim_snoc] at g1
    obtain ⟨j', q1, q2⟩ := child_arc hr g1 g2
    by_cases hjj : j' = j
    · subst hjj
      rw [arc_eq] at q2
      exact ⟨q2.1.ne', q2.2.ne⟩
    · have hdis : ∀ m ∈ Ioo (ends (Φ.path z a) j').1 (ends (Φ.path z a) j').2, m ∉ Ioo (ends (Φ.path z a) j).1 (ends (Φ.path z a) j).2 :=
        fun m hm hm' => P1232.arc_disjoint (h.good a).2.1.1 hjj (arc_eq _ j' ▸ hm) (arc_eq _ j ▸ hm')
      rw [arc_eq] at q2
      constructor <;> intro he
      · obtain ⟨y, y1, y2⟩ := exists_between (lt_min q2.2 (he ▸ hne))
        exact hdis y ⟨q2.1.trans y1, y2.trans_le (min_le_left _ _)⟩ ⟨he ▸ y1, y2.trans_le (min_le_right _ _)⟩
      · obtain ⟨y, y1, y2⟩ := exists_between (max_lt q2.1 (he ▸ hne))
        exact hdis y ⟨(le_max_left _ _).trans_lt y1, y2.trans q2.2⟩ ⟨(le_max_right _ _).trans_lt y1, he ▸ y2⟩

/-- **The ends of the windows.** -/
theorem window_ends (h : Tame Φ z) (h0 : Φ.start = none) (a : List ℕ) :
    0 ≤ (Φ.rim z a).lo ∧ (Φ.rim z a).lo < (Φ.rim z a).hi ∧ (Φ.rim z a).hi ≤ 1 ∧
      ∀ i, P661.entryAt Φ z a i ≠ (Φ.rim z a).lo ∧ P661.entryAt Φ z a i ≠ (Φ.rim z a).hi := by
  have whole : ∀ {b : List ℕ}, Φ.rim z b = Rim.whole b → 0 ≤ (Φ.rim z b).lo ∧ (Φ.rim z b).lo < (Φ.rim z b).hi ∧ (Φ.rim z b).hi ≤ 1 ∧
      ∀ i, P661.entryAt Φ z b i ≠ (Φ.rim z b).lo ∧ P661.entryAt Φ z b i ≠ (Φ.rim z b).hi := fun {b} hb => by
    have hm := fun i => h.marks.1 (Φ.rim z b).birth (i + 1)
    unfold P661.entryAt
    refine ⟨by rw [hb]; exact le_rfl, by rw [hb]; exact one_pos, by rw [hb]; exact le_rfl, fun i => ⟨?_, ?_⟩⟩
    · have := (hm i).1; rw [hb] at this ⊢; exact this.ne'
    · have := (hm i).2; rw [hb] at this ⊢; exact this.ne
  induction a using List.reverseRecOn with
  | nil =>
    refine whole ?_
    change startRim Φ.start = _
    rw [h0]; rfl
  | append_singleton a k ih =>
    obtain ⟨i1, i2, i3, i4⟩ := ih
    by_cases hb : (Φ.rim z (a ++ [k])).birth = a ++ [k]
    · refine whole ?_
      rcases P1232.child_window (Φ.rim z a) (Φ.path z a) k (a ++ [k]) with h3 | ⟨h3, -⟩
      · rw [rim_snoc, h3]
      · obtain ⟨-, hb', -⟩ := h.state h0 a
        rw [rim_snoc, h3] at hb
        rw [hb] at hb'
        simp at hb'
    · obtain ⟨hr, -, -⟩ := h.state h0 a
      rw [rim_snoc] at hb
      obtain ⟨j, hj, e1, e2, e3, e4⟩ := child_ends hb
      rw [← rim_snoc] at e1 e2 e3 e4
      have e4' := e4
      rw [e2, e3, max_lt_iff, lt_min_iff, lt_min_iff] at e4'
      have hne : (ends (Φ.path z a) j).1 < (ends (Φ.path z a) j).2 := by
        have := e4'.2.2
        unfold Rim.back at this
        have := (add_lt_add_iff_right _).1 this
        exact (div_lt_div_iff_of_pos_right hr).1 this
      refine ⟨e2 ▸ i1.trans (le_max_left _ _), e4, e3 ▸ (min_le_left _ _).trans i3, fun i => ?_⟩
      have e : P661.entryAt Φ z (a ++ [k]) i = P661.entryAt Φ z a i := by unfold P661.entryAt; rw [e1]
      rw [e]
      obtain ⟨n1, n2⟩ := i4 i
      constructor <;> intro he
      · have hi : P661.entryAt Φ z a i ∈ Ioo (Φ.rim z a).lo (Φ.rim z a).hi :=
          ⟨lt_of_le_of_ne (he ▸ e2 ▸ le_max_left _ _) n1.symm, he ▸ e4.trans_le (e3 ▸ min_le_left _ _)⟩
        have h5 : P661.entryAt Φ z a i = (Φ.rim z a).back (ends (Φ.path z a) j).1 := by
          rw [e2] at he
          rcases max_choice (Φ.rim z a).lo ((Φ.rim z a).back (ends (Φ.path z a) j).1) with h6 | h6
          · exact absurd (he.trans h6) n1
          · exact he.trans h6
        exact (inner_ends h h0 hi hj hne).1 (by rw [h5, own_back hr.ne'])
      · have hi : P661.entryAt Φ z a i ∈ Ioo (Φ.rim z a).lo (Φ.rim z a).hi :=
          ⟨he ▸ (e2 ▸ le_max_left _ _ : (Φ.rim z a).lo ≤ (Φ.rim z (a ++ [k])).lo).trans_lt e4, lt_of_le_of_ne (he ▸ e3 ▸ min_le_left _ _) n2⟩
        have h5 : P661.entryAt Φ z a i = (Φ.rim z a).back (ends (Φ.path z a) j).2 := by
          rw [e3] at he
          rcases min_choice (Φ.rim z a).hi ((Φ.rim z a).back (ends (Φ.path z a) j).2) with h6 | h6
          · exact absurd (he.trans h6) n2
          · exact he.trans h6
        exact (inner_ends h h0 hi hj hne).2 (by rw [h5, own_back hr.ne'])

/-- Entry i of the list of the disk at b, as a fraction of its rim counted from the source. -/
def ent (τ : SideTree) (b : List ℕ) (i : ℕ) : ℝ := Int.fract (lab τ b i - (τ b).2.1)

/-- The list of the disk at a was born at b. -/
structure Born (τ : SideTree) (b a : List ℕ) : Prop where
  pre : b <+: a
  root : ¬ Goes τ b
  goes : ∀ b', b <+: b' → b' <+: a → b' ≠ b → Goes τ b'

/-- **The clause on the limit.** Entry j has neighbours i, i' in the list, all three on the disk at a, or none of them; in the second case
another entry m, not between them, is on the disk. -/
def Sharp (τ : SideTree) : Prop := ∀ a b, Born τ b a → ∀ j, ∃ i i', 0 < ent τ b i ∧ ent τ b i < ent τ b j ∧ ent τ b j < ent τ b i' ∧
  ((Here τ a i ∧ Here τ a j ∧ Here τ a i') ∨ (¬ Here τ a i ∧ ¬ Here τ a j ∧ ¬ Here τ a i' ∧
    ∃ m, Here τ a m ∧ (ent τ b m < ent τ b i ∨ ent τ b i' < ent τ b m)))

/-- Each list is dense. -/
def Thick (τ : SideTree) : Prop := ∀ b, ¬ Goes τ b → ∀ q r : ℚ, 0 ≤ q → q < r → r ≤ 1 → ∃ m, (q : ℝ) < ent τ b m ∧ ent τ b m < r

theorem born_birth (h : Tame Φ z) (h0 : Φ.start = none) {r : ℝ} {b a : List ℕ} (H : Born (fanSide Φ r z) b a) : (Φ.rim z a).birth = b := by
  obtain ⟨⟨s, rfl⟩, h1, h2⟩ := H
  have h1 : (Φ.rim z b).birth = b := by
    by_contra hn; exact h1 ((h.goes h0 b).2 hn)
  induction s using List.reverseRecOn with
  | nil => rwa [List.append_nil]
  | append_singleton s k ih =>
    have ih := ih fun b' g1 g2 => h2 b' g1 (g2.trans ⟨[k], by simp⟩)
    have h3 := (h.goes h0 _).1 (h2 (b ++ (s ++ [k])) ⟨_, rfl⟩ (List.prefix_refl _) (by simp))
    rw [← List.append_assoc] at h3 ⊢
    rw [rim_snoc] at h3 ⊢
    rcases P1232.child_window (Φ.rim z (b ++ s)) (Φ.path z (b ++ s)) k (b ++ s ++ [k]) with h4 | ⟨h4, -⟩
    · rw [h4] at h3; exact absurd rfl h3
    · rw [h4, ih]

theorem ent_fan (h : Tame Φ z) (h0 : Φ.start = none) {r : ℝ} {b : List ℕ} (hb : (Φ.rim z b).birth = b) (i : ℕ) :
    ent (fanSide Φ r z) b i = Φ.marks z b (i + 1) := by
  have hf : Φ.Fresh z b := (fresh_iff h0 b).2 hb
  have hw : Φ.rim z b = Rim.whole b := by
    rcases List.eq_nil_or_concat b with rfl | ⟨b, k, rfl⟩
    · change startRim Φ.start = _
      rw [h0]; rfl
    · rw [List.concat_eq_append] at *
      rcases P1232.child_window (Φ.rim z b) (Φ.path z b) k (b ++ [k]) with h3 | ⟨h3, -⟩
      · rw [rim_snoc, h3]
      · obtain ⟨-, hb', -⟩ := h.state h0 b
        rw [rim_snoc, h3] at hb
        rw [hb] at hb'
        simp at hb'
  have hm := h.marks.1 b (i + 1)
  have e : P661.entryAt Φ z b i = Φ.marks z b (i + 1) := by unfold P661.entryAt; rw [hb]
  have hin : P661.entryAt Φ z b i ∈ Ioo (Φ.rim z b).lo (Φ.rim z b).hi := by rw [e, hw]; exact hm
  unfold ent
  rw [show lab (fanSide Φ r z) b i = P661.placeAt Φ z b i from (lab_fan b i).trans (ite_eq_left hin)]
  change Int.fract (P661.placeAt Φ z b i - (if Φ.Fresh z b then Φ.marks z b 0 else 0)) = _
  unfold P661.placeAt
  rw [ite_eq_left hf, ite_eq_left hf, e]
  have e2 : Int.fract (Φ.marks z b (i + 1) + Φ.marks z b 0) - Φ.marks z b 0 =
      Φ.marks z b (i + 1) - (⌊Φ.marks z b (i + 1) + Φ.marks z b 0⌋ : ℤ) := by unfold Int.fract; ring
  rw [e2, Int.fract_sub_intCast]
  exact Int.fract_eq_self.2 ⟨hm.1.le, hm.2⟩

theorem fan_sharp (h : Tame Φ z) (h0 : Φ.start = none) (hd : ∀ b u v, 0 ≤ u → u < v → v ≤ 1 → ∃ n, Φ.marks z b (n + 1) ∈ Ioo u v)
    (r : ℝ) : Sharp (fanSide Φ r z) ∧ Thick (fanSide Φ r z) := by
  have hroot : ∀ b, ¬ Goes (fanSide Φ r z) b → (Φ.rim z b).birth = b := fun b h1 => by
    by_contra hn; exact h1 ((h.goes h0 b).2 hn)
  constructor
  · intro a b H j
    have hb := hroot b H.root
    have ha := born_birth h h0 H
    obtain ⟨w1, w2, w3, w4⟩ := window_ends h h0 a
    have here : ∀ i, Here (fanSide Φ r z) a i ↔ Φ.marks z b (i + 1) ∈ Ioo (Φ.rim z a).lo (Φ.rim z a).hi := fun i => by
      rw [h.here h0]; change P661.entryAt Φ z a i ∈ _ ↔ _; unfold P661.entryAt; rw [ha]
    have w4 : Φ.marks z b (j + 1) ≠ (Φ.rim z a).lo ∧ Φ.marks z b (j + 1) ≠ (Φ.rim z a).hi := by
      have := w4 j; unfold P661.entryAt at this; rwa [ha] at this
    have hm := h.marks.1 b (j + 1)
    simp only [ent_fan h h0 hb, here]
    generalize Φ.marks z b (j + 1) = u at *
    generalize (Φ.rim z a).lo = l at *
    generalize (Φ.rim z a).hi = m at *
    rcases lt_or_gt_of_ne w4.1 with h1 | h1
    · obtain ⟨i, i1, i2⟩ := hd b 0 u le_rfl hm.1 hm.2.le
      obtain ⟨i', i3, i4⟩ := hd b u l hm.1.le h1 (w2.le.trans w3)
      obtain ⟨n, n1, n2⟩ := hd b l m w1 w2 w3
      exact ⟨i, i', i1, i2, i3, .inr ⟨fun h => by linarith [h.1], fun h => by linarith [h.1], fun h => by linarith [h.1], n, ⟨n1, n2⟩, .inr (by linarith)⟩⟩
    · rcases lt_or_gt_of_ne w4.2 with h2 | h2
      · obtain ⟨i, i1, i2⟩ := hd b l u w1 h1 hm.2.le
        obtain ⟨i', i3, i4⟩ := hd b u m hm.1.le h2 w3
        exact ⟨i, i', w1.trans_lt i1, i2, i3, .inl ⟨⟨i1, i2.trans h2⟩, ⟨h1, h2⟩, h1.trans i3, i4⟩⟩
      · obtain ⟨i, i1, i2⟩ := hd b m u (w1.trans w2.le) h2 hm.2.le
        obtain ⟨i', i3, i4⟩ := hd b u 1 hm.1.le hm.2 le_rfl
        obtain ⟨n, n1, n2⟩ := hd b l m w1 w2 w3
        exact ⟨i, i', (w1.trans w2.le).trans_lt i1, i2, i3, .inr ⟨fun h => by linarith [h.2], fun h => by linarith [h.2], fun h => by linarith [h.2], n, ⟨n1, n2⟩, .inl (by linarith)⟩⟩
  · intro b h1 q s h2 h3 h4
    obtain ⟨n, n1, n2⟩ := hd b q s (by exact_mod_cast h2) (by exact_mod_cast h3) (by exact_mod_cast h4)
    exact ⟨n, by rw [ent_fan h h0 (hroot b h1)]; exact n1, by rw [ent_fan h h0 (hroot b h1)]; exact n2⟩

end CriticalFK.P1879
