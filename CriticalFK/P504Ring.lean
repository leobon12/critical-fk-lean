import CriticalFK.P487Ring
import CriticalFK.P487Bridge

/-! Vertices of a ring with both of its disks, every perimeter allowed (the outer disk may be
a point, and all of its sides may be ring bases). `s` is any function of the vertices. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P504
open S03 Function I01 S08 P160 P487

/-- The inner bases before `i`. -/
def cf (w : List Bool) (i : ℕ) : ℕ := ((w.take i).filter (fun b => b == false)).length

theorem cf_succ {w : List Bool} (i : Fin w.length) :
    cf w (i.val + 1) = cf w i.val + if w[i] = false then 1 else 0 := by
  unfold cf
  have : w.take (i.val + 1) = w.take i.val ++ [w[i.val]] := by simp
  rw [this, List.filter_append, List.length_append]
  congr 1
  change _ = if w[i.val] = false then 1 else 0
  cases w[i.val] <;> rfl

theorem cf_mono (w : List Bool) {i j : ℕ} (h : i ≤ j) : cf w i ≤ cf w j :=
  (List.Sublist.filter _ (List.take_sublist_take_left h)).length_le

variable {l q : ℕ} {D : Disk l} {E : Disk q} {w : List Bool}

structure Word (l q : ℕ) (w : List Bool) : Prop where
  pos : 0 < w.length
  first : w[0] = true
  inner : cf w w.length = l
  outer : ct w w.length ≤ q + 1

theorem base_false {i : Fin w.length} (h : w[i] = false) : faceBase D E w i =
    (boundaryDart D ((l - cf w i.val) % l)).map (Sum.inl ∘ Sum.inl ∘ Sum.inl) := by
  unfold faceBase cf
  simp only [h, Bool.false_eq_true, ite_false]

section inv
variable {β : Type} (s : FaceDart D E w.length → β) (H : Word l q w)
  (hs : ∀ x, s (faceNext D E w (faceFlip D E x)) = s x)
include H

theorem ct_pos {i : ℕ} (hi : 0 < i) : 0 < ct w i := by
  have h := ct_succ (⟨0, H.pos⟩ : Fin w.length)
  have h1 : w[(⟨0, H.pos⟩ : Fin w.length)] = true := H.first
  rw [h1] at h
  have := ct_mono w (show 0 + 1 ≤ i by omega)
  simp only [ite_true] at h; omega

theorem base_zero : faceBase D E w ⟨0, H.pos⟩ = some (.inl (.inr true)) := by
  rw [ring_base_true (show w[(⟨0, H.pos⟩ : Fin w.length)] = true from H.first)]
  exact ite_eq_left (by simp [ct])

theorem inner_pos {i : Fin w.length} (h : w[i] = false) : 0 < l := by
  have h1 := cf_succ i
  rw [h, ite_eq_left rfl] at h1
  have := cf_mono w (show i.val + 1 ≤ w.length from i.isLt)
  have := H.inner; omega

theorem outer_pos {i : Fin w.length} (h : w[i] = true) (h0 : ct w i.val ≠ 0) : 0 < q := by
  have := ct_lt h; have := H.outer; omega

include hs

/-- Position 0 seen from the last one. -/
theorem last_link {j : Fin w.length} (hj : j.val + 1 = w.length) :
    s (.inr (j, true)) = s (.inl (.inr true)) := by
  rw [← hs (.inr (j, true))]
  change s (faceNext D E w (.inr (cyclicNext j, false))) = _
  have e : cyclicNext j = ⟨0, H.pos⟩ := Fin.ext (by
    rcases next_cases j with h | h
    · have := (cyclicNext j).isLt; omega
    · exact h.1)
  have h1 : w[(⟨0, H.pos⟩ : Fin w.length)] = true := H.first
  rw [e, next_ring, h1, ite_eq_right (by simp), base_zero H]; rfl

theorem first_link : s (.inr (⟨0, H.pos⟩, true)) = s (.inl (.inr false)) := by
  rw [← hs (.inl (.inr false))]
  change _ = s (faceNext D E w (.inl (.inr true)))
  obtain ⟨i, hi, hn⟩ := next_base ⟨_, base_zero (D := D) (E := E) H⟩
  rcases base_cases i _ hi with ⟨h2, h3, _⟩ | ⟨_, _, a, _, h⟩ | ⟨_, a, h⟩
  · have : i = ⟨0, H.pos⟩ := Fin.ext (by
      by_contra h
      exact (ct_pos H (Nat.pos_of_ne_zero h)).ne' h3)
    subst this
    rw [hn, h2]
  · cases h
  · cases h

/-- A link end is a boundary vertex of the outer disk, before the last outer base. -/
theorem outer_link_lt : ∀ (r : ℕ) (i : Fin w.length), i.val + 1 + r = w.length →
    ct w (i.val + 1) < ct w w.length →
    ∀ a, boundaryDart E (ct w (i.val + 1) - 1) = some a →
      s (.inr (i, true)) = s (.inl (.inl (.inr a))) := by
  intro r
  induction r with
  | zero => intro i hi hc; rw [show i.val + 1 = w.length by omega] at hc; omega
  | succ r ih =>
    intro i hi hc a ha
    have hl : i.val + 1 < w.length := by omega
    have e : cyclicNext i = ⟨i.val + 1, hl⟩ := Fin.ext (by
      rcases next_cases i with h | h
      · exact h
      · omega)
    rw [← hs (.inr (i, true))]
    change s (faceNext D E w (.inr (cyclicNext i, false))) = _
    rw [e, next_ring]
    have h3 := ct_succ (⟨i.val + 1, hl⟩ : Fin w.length)
    cases hw : w[(⟨i.val + 1, hl⟩ : Fin w.length)] with
    | false =>
      rw [hw] at h3
      simp only [Bool.false_eq_true, ite_false, Nat.add_zero] at h3
      rw [ite_eq_left rfl]
      exact ih ⟨i.val + 1, hl⟩ (by simp only; omega) (by rw [h3]; exact hc) a (by rw [h3]; exact ha)
    | true =>
      have h0 : ct w (i.val + 1) ≠ 0 := (ct_pos H (Nat.succ_pos _)).ne'
      rw [ite_eq_right (by simp), ring_base_true hw]
      simp only [h0, ite_false, ha]
      rfl

theorem outer_link_eq : ∀ (r : ℕ) (i : Fin w.length), i.val + 1 + r = w.length →
    ct w (i.val + 1) = ct w w.length → s (.inr (i, true)) = s (.inl (.inr true)) := by
  intro r
  induction r with
  | zero => intro i hi _; exact last_link s H hs (by omega)
  | succ r ih =>
    intro i hi hc
    have hl : i.val + 1 < w.length := by omega
    have e : cyclicNext i = ⟨i.val + 1, hl⟩ := Fin.ext (by
      rcases next_cases i with h | h
      · exact h
      · omega)
    have hw : w[(⟨i.val + 1, hl⟩ : Fin w.length)] = false := by
      by_contra h
      have := ct_lt (i := ⟨i.val + 1, hl⟩) (by simpa using h)
      simp only at this; omega
    have h3 := ct_succ (⟨i.val + 1, hl⟩ : Fin w.length)
    rw [hw] at h3
    simp only [Bool.false_eq_true, ite_false, Nat.add_zero] at h3
    rw [← hs (.inr (i, true))]
    change s (faceNext D E w (.inr (cyclicNext i, false))) = _
    rw [e, next_ring, hw, ite_eq_left rfl]
    exact ih ⟨i.val + 1, hl⟩ (by simp only; omega) (by rw [h3]; exact hc)

omit H in
theorem root_next (hq : ct w w.length - 1 < q) {a : DiskDart E}
    (ha : boundaryDart E (ct w w.length - 1) = some a) :
    s (.inl (.inr true)) = s (.inl (.inl (.inr a))) := by
  rw [← hs (.inl (.inr true))]
  change s (faceNext D E w (.inl (.inr false))) = _
  rw [next_nobase]
  · simp only [← ct_total, hq, ite_true, ha]; rfl
  · rintro ⟨i, hi⟩
    rcases base_cases i _ hi with ⟨_, _, h⟩ | ⟨_, _, a, _, h⟩ | ⟨_, a, h⟩ <;> cases h

omit H in
theorem root_loop (hq : ¬ ct w w.length - 1 < q) :
    s (.inl (.inr true)) = s (.inl (.inr false)) := by
  rw [← hs (.inl (.inr true))]
  change s (faceNext D E w (.inl (.inr false))) = _
  rw [next_nobase]
  · simp only [← ct_total, hq, ite_false]; rfl
  · rintro ⟨i, hi⟩
    rcases base_cases i _ hi with ⟨_, _, h⟩ | ⟨_, _, a, _, h⟩ | ⟨_, a, h⟩ <;> cases h

theorem flip_root_outer {a : DiskDart E} (ha : boundaryDart E (ct w w.length - 1) = some a) :
    s (.inl (.inr true)) = s (.inl (.inl (.inr a))) := by
  by_cases hq : ct w w.length - 1 < q
  · exact root_next s hs hq ha
  · have h0 := pos_of_bd ha
    have h1 := H.outer
    have h2 := ct_succ (⟨0, H.pos⟩ : Fin w.length)
    rw [show w[(⟨0, H.pos⟩ : Fin w.length)] = true from H.first, ite_eq_left rfl,
      show ct w (⟨0, H.pos⟩ : Fin w.length).val = 0 by simp [ct]] at h2
    rw [root_loop s hs hq, ← first_link s H hs]
    refine outer_link_lt s H hs (w.length - 1) ⟨0, H.pos⟩ (by have := H.pos; simp only; omega)
      (by omega) a ?_
    rw [h2, ← ha, show ct w w.length - 1 = 0 + q by omega, boundary_period]

theorem outer_link (i : Fin w.length) {a : DiskDart E}
    (ha : boundaryDart E (ct w (i.val + 1) - 1) = some a) :
    s (.inr (i, true)) = s (.inl (.inl (.inr a))) := by
  have hi := i.isLt
  rcases Nat.lt_or_ge (ct w (i.val + 1)) (ct w w.length) with h | h
  · exact outer_link_lt s H hs (w.length - (i.val + 1)) i (by omega) h a ha
  · have h1 : ct w (i.val + 1) = ct w w.length := le_antisymm (ct_mono w (by omega)) h
    rw [outer_link_eq s H hs (w.length - (i.val + 1)) i (by omega) h1]
    exact flip_root_outer s H hs (h1 ▸ ha)

theorem root_outer {a : DiskDart E} (ha : boundaryDart E 0 = some a) :
    s (.inl (.inr false)) = s (.inl (.inl (.inr a))) := by
  rw [← first_link s H hs]
  refine outer_link s H hs ⟨0, H.pos⟩ ?_
  have h2 := ct_succ (⟨0, H.pos⟩ : Fin w.length)
  rw [show w[(⟨0, H.pos⟩ : Fin w.length)] = true from H.first, ite_eq_left rfl,
    show ct w (⟨0, H.pos⟩ : Fin w.length).val = 0 by simp [ct]] at h2
  rw [h2]; exact ha

/-- `s` is a function of the vertices of the outer disk. -/
theorem outer_step (a : DiskDart E) : s (.inl (.inl (.inr (diskNext E (diskFlip E a))))) =
    s (.inl (.inl (.inr a))) := by
  rw [← hs (.inl (.inl (.inr a)))]
  change _ = s (faceNext D E w (.inl (.inl (.inr (diskFlip E a)))))
  by_cases h : ∃ i, faceBase D E w i = some (.inl (.inl (.inr (diskFlip E a))))
  · obtain ⟨i, hi, hn⟩ := next_base h
    rcases base_cases i _ hi with ⟨_, _, h⟩ | ⟨h2, h3, b, hb, h⟩ | ⟨_, b, h⟩
    · cases h
    · cases h
      rw [hn, h2]
      refine (outer_link s H hs i ?_).symm
      rw [ct_succ, h2, ite_eq_left rfl, ← bd_next E hb]
      congr 1; omega
    · cases h
  · rw [next_nobase h]
    simp only
    split_ifs with h1
    · exact (root_outer s H hs (bd_last h1)).symm
    · rfl

end inv
end CriticalFK.P504
