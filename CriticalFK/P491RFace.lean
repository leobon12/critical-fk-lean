import CriticalFK.P491RRing

/-! P491: the inside of a discovered ring and the outer disk are pieces; the links of the ring start or end at the
frontier of the outer disk. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P491.R
open S03 Function I01 S08 S48

variable {k q : ℕ} {D : Disk k} {E : Disk q} {w : List Bool} {T : Filling} {e : FaceDart D E w.length ≃ DiskDart T.2}

abbrev FJoin (D : Disk k) (E : Disk q) (w : List Bool) (T : Filling) (e : FaceDart D E w.length ≃ DiskDart T.2) : Prop :=
  IsJoin T (faceFlip D E) (faceNext D E w) (faceCrossed D E) (.inl (.inr false)) e

theorem face_slots (H : RW D E w) (h : FJoin D E w T e) (hT : q + 2 = T.1 + ct w true w.length)
    {x : FaceDart D E w.length} (hx : Slot T.2 (e x)) : x = .inl (.inr false) ∨
      ∃ a n, x = .inl (.inl (.inr a)) ∧ boundaryDart E n = some a ∧ ct w true w.length ≤ n + 1 ∧ n < q := by
  obtain ⟨m, hm, h1⟩ := hx.lt
  rw [h.2.2.2 m hm] at h1
  have h2 := e.injective (Option.some.inj h1)
  have h3 := H.ct_pos H.pos
  rcases Nat.eq_zero_or_pos m with rfl | h0
  · exact .inl h2.symm
  · obtain ⟨a, ha⟩ := bd_exists E (by omega) (ct w true w.length - 1 + (m - 1))
    have := H.iter (by omega) ha
    rw [show m - 1 + 1 = m by omega, h2] at this
    exact .inr ⟨a, _, this, ha, by omega, by omega⟩

theorem face_slot (H : RW D E w) (h : FJoin D E w T e) (hT : q + 2 = T.1 + ct w true w.length) {n : ℕ} (hn : n < q)
    (hn' : ct w true w.length ≤ n + 1) {a : DiskDart E} (ha : boundaryDart E n = some a) :
    boundaryDart T.2 (n + 2 - ct w true w.length) = some (e (.inl (.inl (.inr a)))) := by
  have h3 := H.ct_pos H.pos
  have h1 := H.iter (i := n + 1 - ct w true w.length) (by omega)
    (a := a) (by rw [show ct w true w.length - 1 + (n + 1 - ct w true w.length) = n by omega]; exact ha)
  rw [h.2.2.2 _ (by omega), show n + 2 - ct w true w.length = n + 1 - ct w true w.length + 1 by omega, h1]

theorem face_sub_inner (H : RW D E w) (h : FJoin D E w T e) (hT : q + 2 = T.1 + ct w true w.length) :
    Sub T ⟨⟨k, D⟩, fun a => e (.inl (.inl (.inl a)))⟩ where
  inj _ _ h1 := Sum.inl.inj (Sum.inl.inj (Sum.inl.inj (e.injective h1)))
  flip a := h.1 (.inl (.inl (.inl a)))
  cross a := h.2.2.1 (.inl (.inl (.inl a)))
  next a ha := by
    refine ⟨?_, fun h1 => ?_⟩
    · rw [← h.2.1, next_nobase]
      rintro ⟨i, hi⟩
      rcases base_cases i _ hi with ⟨_, _, h⟩ | ⟨_, _, a, _, h⟩ | ⟨_, a, h1, h⟩ <;> cases h
      exact ha h1
    · rcases face_slots H h hT h1 with h2 | ⟨b, n, h2, -⟩ <;> cases h2

theorem face_sub_outer (H : RW D E w) (h : FJoin D E w T e) (hT : q + 2 = T.1 + ct w true w.length) :
    Sub T ⟨⟨q, E⟩, fun a => e (.inl (.inl (.inr a)))⟩ where
  inj _ _ h1 := Sum.inr.inj (Sum.inl.inj (Sum.inl.inj (e.injective h1)))
  flip a := h.1 (.inl (.inl (.inr a)))
  cross a := h.2.2.1 (.inl (.inl (.inr a)))
  next a ha := by
    refine ⟨?_, fun h1 => ?_⟩
    · rw [← h.2.1]
      rcases H.next_outer a with ⟨i, -, -, h3, -⟩ | ⟨-, h4⟩
      · exact (ha ⟨_, h3⟩).elim
      · rw [h4, ite_eq_right fun h1 => ha ⟨_, h1⟩]
    · rcases face_slots H h hT h1 with h2 | ⟨b, n, h2, h3, -⟩
      · cases h2
      · cases h2; exact ha ⟨_, h3⟩

/-- The three darts of an exposed triangle with its base `a`. -/
def RingBase {T : Filling} (R : DiskDart T.2 → Prop) (a : DiskDart T.2) : Prop :=
  ¬ Slot T.2 a ∧ R (diskNext _ a) ∧ R (diskNext _ (diskNext _ a)) ∧ diskCrossed T.2 (diskNext _ a) ∧
    diskCrossed T.2 (diskNext _ (diskNext _ a)) ∧ diskNext _ (diskNext _ (diskNext _ a)) = a

theorem face_ringBase (h : FJoin D E w T e) {x : (DiskDart D ⊕ DiskDart E) ⊕ Bool}
    (hx : ∃ i, faceBase D E w i = some (.inl x)) (hs : ¬ Slot T.2 (e (.inl x))) :
    RingBase (fun d => ∃ y, d = e (.inr y)) (e (.inl x)) := by
  obtain ⟨i, b, h1, h2, h3⟩ := base_triangle hx
  refine ⟨hs, ?_⟩
  rw [← h.2.1, h1, ← h.2.1, h2, ← h.2.1, h3]
  exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩, (h.2.2.1 _).1 trivial, (h.2.2.1 _).1 trivial, rfl⟩

theorem face_slot_inner (H : RW D E w) (h : FJoin D E w T e) (hT : q + 2 = T.1 + ct w true w.length)
    {a : DiskDart D} (ha : Slot D a) : RingBase (fun d => ∃ y, d = e (.inr y)) (e (.inl (.inl (.inl a)))) :=
  face_ringBase h (H.inner_base ha) fun h1 => by
    rcases face_slots H h hT h1 with h2 | ⟨b, n, h2, -⟩ <;> cases h2

theorem face_slot_outer (H : RW D E w) (h : FJoin D E w T e) (hT : q + 2 = T.1 + ct w true w.length)
    {a : DiskDart E} (ha : Slot E a) : Slot T.2 (e (.inl (.inl (.inr a)))) ∨
      RingBase (fun d => ∃ y, d = e (.inr y)) (e (.inl (.inl (.inr a)))) := by
  obtain ⟨n, hn, ha⟩ := ha.lt
  rcases Nat.lt_or_ge (n + 1) (ct w true w.length) with h1 | h1
  · refine .inr (face_ringBase h (H.outer_base h1 ha) fun h2 => ?_)
    rcases face_slots H h hT h2 with h2 | ⟨b, m, h2, h3, h4, h5⟩
    · cases h2
    · cases h2
      have := bd_inj E hn h5 (ha.trans h3.symm)
      omega
  · exact .inl ⟨_, face_slot H h hT hn h1 ha⟩

section
variable {β : Type*} {s : DiskDart T.2 → β}

theorem face_turn (h : FJoin D E w T e) (hs : Turn T s) (x : FaceDart D E w.length) :
    s (e (faceNext D E w (faceFlip D E x))) = s (e x) := by rw [h.2.1, h.1, hs]

theorem face_turn_outer (H : RW D E w) (h : FJoin D E w T e) (hs : Turn T s) :
    Turn ⟨q, E⟩ (fun a => s (e (.inl (.inl (.inr a))))) := fun a => outer_inv (fun x => s (e x)) H (face_turn h hs) a

/-- Each link starts or ends at a slot of the outer disk. -/
theorem face_links (H : RW D E w) (h : FJoin D E w T e) (hs : Turn T s) (y : Fin w.length × Bool) :
    ∃ b, Slot E b ∧ (s (e (.inr y)) = s (e (.inl (.inl (.inr b)))) ∨
      s (diskFlip _ (e (.inr y))) = s (e (.inl (.inl (.inr b))))) := by
  have key : ∀ i : Fin w.length, ∃ b, Slot E b ∧ s (e (.inr (i, true))) = s (e (.inl (.inl (.inr b)))) := fun i => by
    have h3 := H.ct_pos H.pos
    have h4 := H.outer
    obtain ⟨a, ha⟩ := bd_exists E (by omega) (ct w true (i.val + 1) - 1)
    exact ⟨a, ⟨_, ha⟩, link_inv' (fun x => s (e x)) H (face_turn h hs) i ha⟩
  obtain ⟨i, _ | _⟩ := y
  · obtain ⟨b, h1, h2⟩ := key (cyclicPrev i)
    exact ⟨b, h1, .inr (by rw [← h.1]; exact h2)⟩
  · obtain ⟨b, h1, h2⟩ := key i
    exact ⟨b, h1, .inl h2⟩

theorem face_at (H : RW D E w) (h : FJoin D E w T e) (hT : q + 2 = T.1 + ct w true w.length) {m : ℕ} {x : β}
    (hm : m + 1 < T.1) (hx : At T s (m + 1) x) :
    At ⟨q, E⟩ (fun a => s (e (.inl (.inl (.inr a))))) (ct w true w.length - 1 + m) x := by
  have h3 := H.ct_pos H.pos
  have h4 := H.outer
  obtain ⟨a, ha⟩ := bd_exists E (by omega) (ct w true w.length - 1 + m)
  obtain ⟨b, hb, rfl⟩ := hx
  rw [h.2.2.2 _ hm, H.iter (by omega) ha] at hb
  exact ⟨a, ha, congrArg s (Option.some.inj hb)⟩

theorem face_at_root (H : RW D E w) (h : FJoin D E w T e) (hT : q + 2 = T.1 + ct w true w.length) (hs : Turn T s)
    {x : β} (h0 : 0 < T.1) (hx : At T s 0 x) : At ⟨q, E⟩ (fun a => s (e (.inl (.inl (.inr a))))) 0 x := by
  have h3 := H.ct_pos H.pos
  have h4 := H.outer
  obtain ⟨a, ha⟩ := bd_exists E (by omega) 0
  obtain ⟨b, hb, rfl⟩ := hx
  rw [h.2.2.2 _ h0] at hb
  exact ⟨a, ha, (root_inv (fun x => s (e x)) H (face_turn h hs) ha).trans (congrArg s (Option.some.inj hb))⟩
end

/-! The words of `I01.runWord`. -/

def word (l : List ℕ) : List Bool := (l.map fun r => true :: List.replicate r false).flatten
def ord (s : F14.Side) (runs : List ℕ) : List ℕ := if s = .left then runs else runs.reverse

theorem word_true (l : List ℕ) : ((word l).filter (fun c => c == true)).length = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have : word (a :: l) = true :: (List.replicate a false ++ word l) := by simp [word]
    rw [this]; simp only [beq_true] at ih; simp [List.filter_append, ih]

theorem word_false (l : List ℕ) : ((word l).filter (fun c => c == false)).length = l.sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have : word (a :: l) = true :: (List.replicate a false ++ word l) := by simp [word]
    rw [this]; simp only [beq_false] at ih; simp [List.filter_append, ih]

theorem run_true (s : F14.Side) (runs : List ℕ) :
    ct (runWord s runs) true (runWord s runs).length = runs.length := by
  unfold ct; rw [List.take_length]
  refine (word_true (ord s runs)).trans ?_
  unfold ord; split_ifs <;> simp

theorem run_false (s : F14.Side) (runs : List ℕ) :
    ct (runWord s runs) false (runWord s runs).length = runs.sum := by
  unfold ct; rw [List.take_length]
  refine (word_false (ord s runs)).trans ?_
  unfold ord; split_ifs <;> simp

theorem run_RW {k q : ℕ} (D : Disk k) (E : Disk q) (s : F14.Side) {runs : List ℕ}
    (h : 0 < runs.length) (hk : k = runs.sum) (hq : runs.length ≤ q) : RW D E (runWord s runs) := by
  have h2 : (runWord s runs)[0]? = some true := by
    have h1 : 0 < (ord s runs).length := by unfold ord; split_ifs <;> simpa using h
    have : ∀ l : List ℕ, 0 < l.length → (word l)[0]? = some true := by
      intro l hl
      cases l with
      | nil => simp at hl
      | cons a l => simp [word]
    exact this _ h1
  exact ⟨(List.getElem?_eq_some_iff.1 h2).1, (List.getElem?_eq_some_iff.1 h2).2, (run_false s runs).trans hk.symm,
    by rw [run_true]; exact hq⟩

end CriticalFK.P491.R
