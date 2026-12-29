import CriticalFK.P490Face

/-! P1286: vertex turns around a ring of triangles at the root. Unlike `P490.RW`
the word may have one base more than the outer disk has slots: this is the case of
a parent of perimeter one, whose active edge is a loop. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P1286
open S03 Function I01 P490

variable {k q : ℕ} {D : Disk k} {E : Disk q} {w : List Bool}

/-- The standing assumptions; `outer` allows a parent of perimeter one. -/
structure RW1 (q : ℕ) (w : List Bool) : Prop where
  pos : 0 < w.length
  first : w[0] = true
  outer : ct w true w.length ≤ q + 1

theorem RW1.ct_pos (H : RW1 q w) {i : ℕ} (hi : 0 < i) : 0 < ct w true i := by
  have h := ct_succ true (⟨0, H.pos⟩ : Fin w.length)
  have h1 : w[(⟨0, H.pos⟩ : Fin w.length)] = true := H.first
  rw [h1] at h
  have := ct_mono w true (show 0 + 1 ≤ i by omega)
  simp only [ite_true] at h; omega

/-- One turn at the outer end of a link. -/
theorem RW1.turn_link (H : RW1 q w) (i : Fin w.length) :
    (i.val + 1 = w.length ∧ faceNext D E w (.inr (cyclicNext i, false)) = .inl (.inr true)) ∨
    (∃ h : i.val + 1 < w.length, w[i.val + 1] = false ∧
      faceNext D E w (.inr (cyclicNext i, false)) = .inr (⟨i.val + 1, h⟩, true)) ∨
    (∃ h : i.val + 1 < w.length, w[i.val + 1] = true ∧
      ∃ a, boundaryDart E (ct w true (i.val + 1) - 1) = some a ∧
      faceNext D E w (.inr (cyclicNext i, false)) = .inl (.inl (.inr a))) := by
  rcases P160.next_cases i with h | ⟨h, h'⟩
  · have hl : i.val + 1 < w.length := h ▸ (cyclicNext i).isLt
    have e : cyclicNext i = ⟨i.val + 1, hl⟩ := Fin.ext h
    rw [e, next_ring]
    cases hw : w[(⟨i.val + 1, hl⟩ : Fin w.length)] with
    | false => exact .inr (.inl ⟨hl, hw, rfl⟩)
    | true =>
      have h0 : 0 < ct w true (i.val + 1) := H.ct_pos (Nat.succ_pos i.val)
      have h1 : ct w true (i.val + 1) < ct w true w.length := ct_lt hw
      have h2 := H.outer
      obtain ⟨a, ha⟩ := bd_exists E (by omega) (ct w true (i.val + 1) - 1)
      refine .inr (.inr ⟨hl, hw, a, ha, ?_⟩)
      rw [ite_eq_right (by simp), ring_base_true hw]
      change (if ct w true (i.val + 1) = 0 then _ else
        (boundaryDart E (ct w true (i.val + 1) - 1)).map _).getD _ = _
      rw [ite_eq_right (by omega), ha]; rfl
  · refine .inl ⟨h', ?_⟩
    have e : cyclicNext i = ⟨0, H.pos⟩ := Fin.ext h
    have h1 : w[(⟨0, H.pos⟩ : Fin w.length)] = true := H.first
    rw [e, next_ring, h1, ite_eq_right (by simp), ring_base_true h1, ite_eq_left (by simp [ct])]
    rfl

section inv
variable {β : Type*} (s : FaceDart D E w.length → β)

/-- The outer end of a link: the next slot of the outer disk which is a base, or the
end of the active edge when no base follows. -/
theorem link (H : RW1 q w) (hs : ∀ x, s (faceNext D E w (faceFlip D E x)) = s x) :
    ∀ (r : ℕ) (i : Fin w.length), i.val + 1 + r = w.length →
      (ct w true (i.val + 1) = ct w true w.length → s (.inr (i, true)) = s (.inl (.inr true))) ∧
      (ct w true (i.val + 1) < ct w true w.length →
        ∀ a, boundaryDart E (ct w true (i.val + 1) - 1) = some a →
          s (.inr (i, true)) = s (.inl (.inl (.inr a)))) := by
  intro r
  induction r with
  | zero =>
    intro i hi
    rcases H.turn_link (D := D) (E := E) i with ⟨h1, h2⟩ | ⟨hl, -⟩ | ⟨hl, -⟩
    · refine ⟨fun _ => ?_, fun h => ?_⟩
      · rw [← hs (.inr (i, true))]
        change s (faceNext D E w (.inr (cyclicNext i, false))) = _
        rw [h2]
      · rw [h1] at h; omega
    · omega
    · omega
  | succ r ih =>
    intro i hi
    have key : s (.inr (i, true)) = s (faceNext D E w (.inr (cyclicNext i, false))) :=
      (hs (.inr (i, true))).symm
    rcases H.turn_link (D := D) (E := E) i with ⟨h1, h2⟩ | ⟨hl, h1, h2⟩ | ⟨hl, h1, b, hb, h2⟩
    · omega
    · have h3 := ct_succ true (⟨i.val + 1, hl⟩ : Fin w.length)
      have h1 : w[(⟨i.val + 1, hl⟩ : Fin w.length)] = false := h1
      rw [h1] at h3
      simp only [Bool.false_eq_true, ite_false, Nat.add_zero] at h3
      have h4 := ih ⟨i.val + 1, hl⟩ (by simp only; omega)
      simp only [h3] at h4
      rw [key, h2]; exact h4
    · have h3 : ct w true (i.val + 1) < ct w true w.length :=
        ct_lt (i := ⟨i.val + 1, hl⟩) h1
      refine ⟨fun h => by omega, fun _ a ha => ?_⟩
      rw [hb] at ha; cases ha
      rw [key, h2]

theorem link_last (H : RW1 q w) (hs : ∀ x, s (faceNext D E w (faceFlip D E x)) = s x)
    (i : Fin w.length) (h : ct w true (i.val + 1) = ct w true w.length) :
    s (.inr (i, true)) = s (.inl (.inr true)) :=
  (link s H hs (w.length - (i.val + 1)) i (by have := i.isLt; omega)).1 h

theorem link_slot (H : RW1 q w) (hs : ∀ x, s (faceNext D E w (faceFlip D E x)) = s x)
    (i : Fin w.length) (h : ct w true (i.val + 1) < ct w true w.length) {a : DiskDart E}
    (ha : boundaryDart E (ct w true (i.val + 1) - 1) = some a) :
    s (.inr (i, true)) = s (.inl (.inl (.inr a))) :=
  (link s H hs (w.length - (i.val + 1)) i (by have := i.isLt; omega)).2 h a ha

/-- After a left ring the active slot starts at the old tip. -/
theorem slot_zero (H : RW1 q w) (hq : 0 < q)
    (hs : ∀ x, s (faceNext D E w (faceFlip D E x)) = s x)
    {a : DiskDart E} (ha : boundaryDart E 0 = some a) :
    s (.inl (.inl (.inr a))) = s (.inl (.inr false)) := by
  have h1 : w[(⟨0, H.pos⟩ : Fin w.length)] = true := H.first
  obtain ⟨i, hi, hn⟩ := next_base (D := D) (E := E) (w := w) (a := .inr true) ⟨⟨0, H.pos⟩, by
    rw [ring_base_true h1]; exact ite_eq_left (by simp [ct])⟩
  obtain ⟨h2, h3⟩ : w[i] = true ∧ ct w true i.val = 0 := by
    rcases base_cases i _ hi with ⟨h2, h3, _⟩ | ⟨_, _, a, _, h⟩ | ⟨_, a, _, h⟩
    · exact ⟨h2, h3⟩
    · cases h
    · cases h
  have h4 : ct w true (i.val + 1) = 1 := by rw [ct_succ, h2, h3]; rfl
  have h5 : s (.inl (.inr false)) = s (.inr (i, true)) := by
    rw [← hs (.inl (.inr false))]
    change s (faceNext D E w (.inl (.inr true))) = _
    rw [hn, h2]
  rw [h5]
  have h6 := H.ct_pos H.pos
  rcases Nat.lt_or_ge 1 (ct w true w.length) with h7 | h7
  · exact (link_slot s H hs i (by omega) (by rw [h4]; exact ha)).symm
  · rw [link_last s H hs i (by omega), ← hs (.inl (.inr true))]
    change _ = s (faceNext D E w (.inl (.inr false)))
    rw [next_nobase]
    · simp only [← ct_total, show ct w true w.length - 1 = 0 by omega, hq, ite_true, ha]; rfl
    · rintro ⟨j, hj⟩
      rcases base_cases j _ hj with ⟨_, _, h⟩ | ⟨_, _, a, _, h⟩ | ⟨_, a, _, h⟩ <;> cases h

/-- After a right ring with at least two sides on the active strand, the new active
edge and the old one have the same end. -/
theorem slot_last (H : RW1 q w) (h2 : 2 ≤ ct w true w.length)
    (hs : ∀ x, s (faceNext D E w (faceFlip D E x)) = s x)
    {a : DiskDart E} (ha : boundaryDart E (ct w true w.length - 2) = some a) :
    s (faceNext D E w (.inl (.inl (.inr a)))) = s (.inl (.inr true)) := by
  have h3 := H.outer
  obtain ⟨i, hi, hc⟩ := ct_surj (w := w) (b := true) (c := ct w true w.length - 1) (by omega)
  obtain ⟨j, hj, hn⟩ := next_base (D := D) (E := E) (w := w) (a := .inl (.inr a)) ⟨i, by
    rw [ring_base_true hi, hc, ite_eq_right (by omega),
      show ct w true w.length - 1 - 1 = ct w true w.length - 2 by omega, ha]; rfl⟩
  rcases base_cases j _ hj with ⟨_, _, h⟩ | ⟨h4, h5, b, hb, h⟩ | ⟨_, b, _, h⟩
  · cases h
  · cases h
    have h6 := ct_lt h4
    have h7 := bd_inj E (by omega) (by omega) (hb.trans ha.symm)
    rw [hn, h4]
    refine link_last s H hs j ?_
    rw [ct_succ, h4]; simp only [ite_true]; omega
  · cases h

/-- After a ring with one side on the active strand, the last slot of the survivor
ends at the old tip. -/
theorem slot_one (h1 : ct w true w.length = 1) {a : DiskDart E}
    (ha : boundaryDart E (q - 1) = some a) :
    faceNext D E w (.inl (.inl (.inr a))) = .inl (.inr false) := by
  rw [next_nobase]
  · exact ite_eq_left ha
  · rintro ⟨j, hj⟩
    rcases base_cases j _ hj with ⟨_, _, h⟩ | ⟨h4, h5, b, hb, h⟩ | ⟨_, b, _, h⟩
    · cases h
    · have := ct_lt h4; omega
    · cases h
end inv

/-- The word of a code ring satisfies the assumptions, also for perimeter one. -/
theorem run_RW1 (side : F14.Side) {runs : List ℕ} (h : 0 < runs.length)
    (hq : runs.length ≤ q + 1) : RW1 q (runWord side runs) := by
  have h2 : (runWord side runs)[0]? = some true := by
    have h1 : 0 < (ord side runs).length := by unfold ord; split_ifs <;> simpa using h
    have : ∀ l : List ℕ, 0 < l.length → (word l)[0]? = some true := by
      intro l hl
      cases l with
      | nil => simp at hl
      | cons a l => simp [word]
    exact this _ h1
  exact ⟨(List.getElem?_eq_some_iff.1 h2).1, (List.getElem?_eq_some_iff.1 h2).2,
    by rw [run_true]; exact hq⟩

#print axioms slot_zero
#print axioms slot_last
#print axioms slot_one
#print axioms run_RW1
end CriticalFK.P1286
