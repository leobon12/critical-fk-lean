import CriticalFK.P1284Plan
import CriticalFK.P84Words

/-! P1329: the boundary colours of the two children of a ring whose parent is a monogon.
All outer slots of the ring are then used (`q + 1` bases of the colour `true`), and the root is a fixed point.
The outer end of a link has the value of the root or of a slot of the outer disk; the inner base after
it lies on the other side of a crossed dart. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P1329
open I01 S03 S08 P490 P506

section ring
variable {k q : ℕ} {D : Disk k} {E : Disk q} {w : List Bool} {β : Type*}
  (s : FaceDart D E w.length → β)

/-- The root of a monogon is fixed, so both ends of the root edge have the same value. -/
theorem root_flip (hq : ct w true w.length = q + 1)
    (hs : ∀ x, s (faceNext D E w (faceFlip D E x)) = s x) :
    s (.inl (.inr true)) = s (.inl (.inr false)) := by
  rw [← hs (.inl (.inr true))]
  change s (faceNext D E w (.inl (.inr false))) = _
  rw [next_nobase]
  · simp only [← ct_total, hq, Nat.add_sub_cancel, lt_irrefl, ite_false, Option.getD_none]
  · rintro ⟨i, hi⟩
    rcases base_cases i _ hi with ⟨_, _, h⟩ | ⟨_, _, a, _, h⟩ | ⟨_, a, _, h⟩ <;> cases h

theorem ct_pos (h0 : 0 < w.length) (hw : w[0] = true) {i : ℕ} (hi : 0 < i) : 0 < ct w true i := by
  have h := ct_succ true (⟨0, h0⟩ : Fin w.length)
  have h1 : w[(⟨0, h0⟩ : Fin w.length)] = true := hw
  rw [h1] at h
  have := ct_mono w true (show 0 + 1 ≤ i by omega)
  simp only [ite_true] at h; omega

/-- The outer end of a link: the root after the last outer base, a slot of the outer disk before it. -/
theorem link (h0 : 0 < w.length) (hw : w[0] = true) (hq : ct w true w.length = q + 1)
    (hs : ∀ x, s (faceNext D E w (faceFlip D E x)) = s x) :
    ∀ (r : ℕ) (i : Fin w.length), i.val + 1 + r = w.length →
      (ct w true (i.val + 1) = q + 1 ∧ s (.inr (i, true)) = s (.inl (.inr false))) ∨
      ∃ a, Slot E a ∧ s (.inr (i, true)) = s (.inl (.inl (.inr a))) := by
  intro r
  induction r with
  | zero =>
    intro i hi
    refine .inl ⟨by rw [show i.val + 1 = w.length by omega, hq], ?_⟩
    rw [← root_flip s hq hs, ← hs (.inr (i, true))]
    change s (faceNext D E w (.inr (cyclicNext i, false))) = _
    rcases P160.next_cases i with h | ⟨h, _⟩
    · have := (cyclicNext i).isLt
      omega
    · have e : cyclicNext i = ⟨0, h0⟩ := Fin.ext h
      have h1 : w[(⟨0, h0⟩ : Fin w.length)] = true := hw
      rw [e, next_ring, h1, ite_eq_right (by simp), ring_base_true h1, ite_eq_left (by simp [ct])]
      rfl
  | succ r ih =>
    intro i hi
    have hl : i.val + 1 < w.length := by omega
    have e : cyclicNext i = ⟨i.val + 1, hl⟩ := by
      rcases P160.next_cases i with h | ⟨_, h⟩
      · exact Fin.ext h
      · omega
    have hx : s (faceNext D E w (.inr (⟨i.val + 1, hl⟩, false))) = s (.inr (i, true)) := by
      rw [← e]; exact hs (.inr (i, true))
    rw [← hx, next_ring]
    cases h1 : w[(⟨i.val + 1, hl⟩ : Fin w.length)] with
    | false =>
      have h3 := ct_succ true (⟨i.val + 1, hl⟩ : Fin w.length)
      rw [h1] at h3
      simp only [Bool.false_eq_true, ite_false, Nat.add_zero] at h3
      have h4 := ih ⟨i.val + 1, hl⟩ (by simp only; omega)
      simp only [h3] at h4
      exact h4
    | true =>
      have h3 : 0 < ct w true (i.val + 1) := ct_pos h0 hw (Nat.succ_pos i.val)
      have h4 : ct w true (i.val + 1) < ct w true w.length := ct_lt h1
      obtain ⟨a, ha⟩ := bd_exists E (by omega) (ct w true (i.val + 1) - 1)
      refine .inr ⟨a, ⟨_, ha⟩, ?_⟩
      rw [ite_eq_right (by simp), ring_base_true h1]
      change s ((if ct w true (i.val + 1) = 0 then _ else
        (boundaryDart E (ct w true (i.val + 1) - 1)).map _).getD _) = _
      rw [ite_eq_right (by omega), ha]; rfl

/-- A nonempty outer rim has a slot with the value of the root. -/
theorem outer_slot (h0 : 0 < w.length) (hw : w[0] = true) (hq : ct w true w.length = q + 1)
    (hs : ∀ x, s (faceNext D E w (faceFlip D E x)) = s x) (hpos : 0 < q) :
    ∃ a, Slot E a ∧ s (.inl (.inl (.inr a))) = s (.inl (.inr false)) := by
  have h1 : w[(⟨0, h0⟩ : Fin w.length)] = true := hw
  obtain ⟨i, hi, hn⟩ := next_base (D := D) (E := E) (w := w) (a := .inr true) ⟨⟨0, h0⟩, by
    rw [ring_base_true h1]; exact ite_eq_left (by simp [ct])⟩
  rcases base_cases i _ hi with ⟨h2, h3, _⟩ | ⟨_, _, a, _, h⟩ | ⟨_, a, _, h⟩
  · have hr : s (.inr (i, true)) = s (.inl (.inr false)) := by
      rw [← hs (.inl (.inr false))]
      change _ = s (faceNext D E w (.inl (.inr true)))
      rw [hn, h2]
    rcases link s h0 hw hq hs (w.length - (i.val + 1)) i (by have := i.isLt; omega) with ⟨h4, _⟩ | ⟨a, ha, h4⟩
    · rw [ct_succ, h2, h3] at h4
      simp only [ite_true] at h4
      omega
    · exact ⟨a, ha, h4.symm.trans hr⟩
  · cases h
  · cases h

/-- A nonempty inner rim has a slot with the value of the inner end of a link. -/
theorem inner_slot (hk : ct w false w.length = k)
    (hs : ∀ x, s (faceNext D E w (faceFlip D E x)) = s x) (hpos : 0 < k) :
    ∃ a, Slot D a ∧ ∃ i : Fin w.length, s (.inl (.inl (.inl a))) = s (faceFlip D E (.inr (i, true))) := by
  obtain ⟨i, h1, _⟩ := ct_surj (w := w) (b := false) (c := 0) (by omega)
  obtain ⟨a, ha⟩ := bd_exists D hpos ((k - ct w false i.val) % k)
  refine ⟨a, ⟨_, ha⟩, i, ?_⟩
  rw [← hs (faceFlip D E (.inr (i, true)))]
  have hf : faceFlip D E (faceFlip D E (.inr (i, true) : FaceDart D E w.length)) = .inr (i, true) := by
    change (Sum.inr (cyclicPrev (cyclicNext i), true) : FaceDart D E w.length) = _
    rw [P84.prev_next]
  rw [hf, next_ring, h1, ite_eq_right (by simp), ring_base_false h1, ha]
  rfl

end ring

theorem Gap2_of : CriticalFK.P1284.Gap2 := by
  intro n M T D E side runs hp hT hm hDc hEc
  obtain ⟨hk, hsum, hper, e, hj, hd, he, hdc, hec, _⟩ := hm
  have hj' := P1284.active_join hT.injective hj
  obtain ⟨hsd, hse⟩ := P1284.face_sub_run hk hsum hper hj'
  have hP := P1284.geometry_placed hT
  have hs := face_turn (s := fun a => P70.sideColor M (T.dart a)) hj' hP.color
  have hq : ct (runWord side runs) true (runWord side runs).length = E.filling.1 + 1 := by
    rw [run_true]; omega
  have hf : ct (runWord side runs) false (runWord side runs).length = D.filling.1 :=
    (run_false side runs).trans hsum
  obtain ⟨h0, hw⟩ : ∃ h : 0 < (runWord side runs).length, (runWord side runs)[0] = true := by
    have h : ∀ l : List ℕ, 0 < l.length → ∃ h : 0 < (word l).length, (word l)[0] = true := by
      intro l hl
      cases l with
      | nil => simp at hl
      | cons a l => exact ⟨by simp [word], by simp [word]⟩
    exact h (ord side runs) (by unfold ord; split_ifs <;> simpa using hk)
  have hroot : P70.sideColor M (T.dart (e (.inl (.inr false)))) = T.blue :=
    hP.rim _ ⟨0, hj'.2.2.2 0 (by omega)⟩
  simp only [hd] at hDc
  simp only [he] at hEc
  have hE : ∀ a, Slot E.filling.2 a →
      P70.sideColor M (T.dart (e (.inl (.inl (.inr a))))) = T.blue := by
    intro a ha
    obtain ⟨b, hb, hc⟩ := outer_slot (fun x => P70.sideColor M (T.dart (e x))) h0 hw hq hs (pos_of_dart a)
    exact P656.piece_rim hP hse hEc hb (hc.trans hroot) a ha
  refine ⟨fun a ha => ?_, fun a ha => by rw [he, hec]; exact hE a ha⟩
  rw [hd, hdc]
  obtain ⟨b, hb, i, hc⟩ := inner_slot (fun x => P70.sideColor M (T.dart (e x))) hf hs (pos_of_dart a)
  refine P656.piece_rim hP hsd hDc hb ?_ a ha
  have hblue : P70.sideColor M (T.dart (e (.inr (i, true)))) = T.blue := by
    rcases link (fun x => P70.sideColor M (T.dart (e x))) h0 hw hq hs _ i
      (Nat.add_sub_of_le i.isLt) with ⟨_, h⟩ | ⟨c, hc, h⟩
    · exact h.trans hroot
    · exact h.trans (hE c hc)
  have hx := (P70.sideColor_flip M (T.dart (e (.inr (i, true))))).2
    ((hP.cross _).1 ((hj'.2.2.1 _).1 trivial))
  rw [← hP.flip, ← hj'.1, hblue] at hx
  have key : ∀ a b : Bool, b ≠ a → a = !b := by decide
  exact hc.trans (key _ _ hx)

#print axioms Gap2_of
end CriticalFK.P1329
