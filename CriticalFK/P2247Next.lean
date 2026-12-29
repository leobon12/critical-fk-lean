import CriticalFK.P2247Slice
import CriticalFK.P2051Fill

/-! P2247: the contact over the crossed side of two slices of a ring is the same in two scenes, if the slices follow each other alike (`Two.move`). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2247
open I01 I01.Wiring S03 S08 P1856 P2051 P2128

/-- The colour of the base of a flag. -/
def hueOf (S : Scene) (t : Fl S) : Bool := decide (side S t = 2)
/-- The flag lies at the end of its letter where the next letter begins; read from its bit and its colour. -/
def up (S : Scene) (β : Bool) (t : Fl S) : Bool := if t.2 = !(hueOf S t) then hueOf S t == β else !(hueOf S t == β)

theorem hue_iff (S : Scene) (t : Fl S) : hueOf S t = true ↔ t.1.1 ∈ S.map.2 := by
  unfold hueOf side; split_ifs with h <;> simp [h]

section one
variable {S : Scene} {N : ℕ} {w : Fin N → Bool} {δ : Fin N → Bool → TutteSide S.map} {β : Bool}

theorem read_up (H : Loop S.map w δ β) {j x t} (h : δ j x = .inl t) : x = up S β t ∧ w j = (hueOf S t == β) := by
  obtain ⟨u, h1, h2, -, h4, h5⟩ := H.tri j
  have hu : hueOf S u = if w j then β else !β := by
    rw [Bool.eq_iff_iff, hue_iff]; exact h5
  have hs : hueOf S (seam S.map u) = hueOf S u := by
    rw [Bool.eq_iff_iff, hue_iff, hue_iff]
    have : (seam S.map u).1.1 = u.1.1 := by
      unfold seam ST1.across
      split_ifs <;> simp_all [ST1.edgeFlip]
    rw [this]
  have hw : w j = (hueOf S u == β) := by rw [hu]; cases w j <;> cases β <;> rfl
  by_cases hx : x = w j
  · subst hx
    obtain rfl := Sum.inl_injective (h1.symm.trans h)
    refine ⟨?_, hw⟩
    unfold up; rw [hu, ite_eq_left h4]; cases w j <;> cases β <;> rfl
  · obtain rfl : x = !w j := by revert hx; cases x <;> cases w j <;> simp
    obtain rfl := Sum.inl_injective (h2.symm.trans h)
    refine ⟨?_, by rw [hs]; exact hw⟩
    unfold up
    rw [hs, ite_eq_right, hw]
    rw [seam_bit, h4, ← hu]; cases hueOf S u <;> simp

theorem Arc.isSome {k s e h : ℕ} (A : Arc S k w δ s e h) (H : Loop S.map w δ β) (n : ℕ) : (S.flag (k,n,false)).isSome = true ↔ n < e - s := by
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨t, ht⟩; obtain ⟨j, h1, -⟩ := (A.flag _ _ _).1 ht; exact h1.1
  · intro hn
    have h1 := turn_lt hn A.head
    have h2 := A.le
    obtain ⟨t, ht⟩ := H.cross ⟨s + turn h n, by omega⟩ (false != w ⟨s + turn h n, by omega⟩)
    exact ⟨t, (A.flag _ _ _).2 ⟨_, ⟨hn, rfl⟩, ht⟩⟩
end one

variable {S S' : Scene} {k l : ℕ} {p q : MosaicPiece S.real.sample} {p' q' : MosaicPiece S'.real.sample} {β : Bool}
  {N : ℕ} {w : Fin N → Bool} {δ : Fin N → Bool → TutteSide S.map} {s e s₁ e₁ : ℕ} {N' : ℕ} {w' : Fin N' → Bool} {δ' : Fin N' → Bool → TutteSide S'.map} {s' e' s₁' e₁' : ℕ}

/-- **The next letter is the same in both scenes.** -/
theorem Two.move (T : Two S k l p q β w δ s e s₁ e₁) (T' : Two S' k l p' q' β w' δ' s' e' s₁' e₁') (hsome : ∀ a, (S.flag a).isSome = (S'.flag a).isSome)
    (hp : front S p = front S' p') (hq : front S q = front S' q') (hf : Follows p q → Follows p' q') {n m : ℕ} {b c : Bool} {t : Fl S} {t' u' : Fl S'}
    (ht : S.flag (k,n,b) = some t) (hu : S.flag (l,m,c) = some (ST1.across S.map.1.val 1 t)) (ht' : S'.flag (k,n,b) = some t') (hu' : S'.flag (l,m,c) = some u')
    (e1 : up S β t = true) (e2 : up S' β t' = up S β t) (e3 : up S' β u' = up S β (ST1.across S.map.1.val 1 t)) : u' = ST1.across S'.map.1.val 1 t' := by
  have L1 : e - s = e' - s' := by
    have h (n) : n < e - s ↔ n < e' - s' := by rw [← T.one.isSome T.loop, ← T'.one.isSome T'.loop, hsome]
    have := h (e - s); have := h (e' - s'); omega
  have L2 : e₁ - s₁ = e₁' - s₁' := by
    have h (n) : n < e₁ - s₁ ↔ n < e₁' - s₁' := by rw [← T.two.isSome T.loop, ← T'.two.isSome T'.loop, hsome]
    have := h (e₁ - s₁); have := h (e₁' - s₁'); omega
  obtain ⟨j, ⟨a1, a2⟩, a3⟩ := (T.one.flag _ _ _).1 ht
  obtain ⟨i, ⟨b1, b2⟩, b3⟩ := (T.two.flag _ _ _).1 hu
  obtain ⟨j', ⟨a1', a2'⟩, a3'⟩ := (T'.one.flag _ _ _).1 ht'
  obtain ⟨i', ⟨b1', b2'⟩, b3'⟩ := (T'.two.flag _ _ _).1 hu'
  rw [(read_up T.loop a3).1, e1] at a3
  have h1 := T.loop.flip j
  rw [a3] at h1
  obtain ⟨rfl, h2⟩ := T.loop.inj _ _ _ _ (b3.trans h1)
  have h3 := (next_iff T.one.lt T.one.le T.two.lt T.two.le T.one.head T.two.head T.same T.apart a1 b1 a2).1 b2
  have h4 : (turn (front S' p') n + 1 < e' - s' ∧ k = l ∧ turn (front S' q') m = turn (front S' p') n + 1) ∨
      (turn (front S' p') n + 1 = e' - s' ∧ turn (front S' q') m = 0 ∧ (s₁' = e' ∨ (e' = N' ∧ s₁' = 0))) := by
    rw [← hp, ← hq, ← L1]
    exact h3.imp id fun h => ⟨h.1, h.2.1, T'.next.2 (hf (T.next.1 h.2.2))⟩
  have h5 := (next_iff T'.one.lt T'.one.le T'.two.lt T'.two.le T'.one.head T'.two.head T'.same T'.apart a1' b1' a2').2 h4
  obtain rfl : i' = cyclicNext j' := Fin.ext (b2'.trans h5.symm)
  rw [(read_up T'.loop a3').1, e2, e1] at a3'
  rw [(read_up T'.loop b3').1, e3, ← (read_up T.loop b3).1, h2] at b3'
  have h6 := T'.loop.flip j'
  rw [a3', b3'] at h6
  exact (Sum.inl_injective h6).symm
end CriticalFK.P2247
