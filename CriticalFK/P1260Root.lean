import CriticalFK.P1260Step
import CriticalFK.P1253Root

/-! P1260: every original vertex is a corner of one of the two root disks, as soon as the blue
one has positive perimeter. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P1260
open S03 I01 P490

theorem cyclic_iterate {m : ℕ} (j : Fin m) (r : ℕ) : (cyclicNext^[r] j).val = (j.val + r) % m := by
  induction r with
  | zero => exact (Nat.mod_eq_of_lt j.isLt).symm
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    change ((cyclicNext^[r] j).val + 1) % m = _
    rw [ih, Nat.mod_add_mod, Nat.add_assoc]

section ring
variable {n : ℕ+} {m : MarkedLoop n} {k l : ℕ} {w : RingWord k l} {D : Disk k} {E : Disk l}
  {e : TutteSide (ST1.representative m.map) ≃ RingDart D E}

/-- The blue end of a ring link lies on the rim of the blue disk. -/
theorem ring_link (H : RingInOriginal m w D E e) (hk : 0 < k) (j : Fin (k+l)) :
    ∃ a, sideOrigin _ (e.symm (.inr (j, true))) = sideOrigin _ (e.symm (.inl (.inl a))) := by
  let s := fun y => sideOrigin _ (e.symm y)
  have hs : ∀ y, s (ringNext w D E y) = s (ringFlip D E y) := by
    intro y
    have h1 : e.symm (ringFlip D E y) = tutteFlip _ (e.symm y) := by
      rw [Equiv.symm_apply_eq, H.1, Equiv.apply_symm_apply]
    have h2 : e.symm (ringNext w D E y) = tutteNext _ (e.symm y) := by
      rw [Equiv.symm_apply_eq, H.2.1, Equiv.apply_symm_apply]
    simp only [s, h1, h2]
    exact origin_end _ _
  have hprev : ∀ i : Fin (k+l), cyclicPrev (cyclicNext i) = i := by
    intro i
    have hi := i.isLt
    apply Fin.ext
    change ((i.val + 1) % (k+l) + (k+l) - 1) % (k+l) = i.val
    rcases (show i.val + 1 < k + l ∨ i.val + 1 = k + l by omega) with h | h
    · rw [Nat.mod_eq_of_lt h, show i.val + 1 + (k+l) - 1 = i.val + (k+l) by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hi]
    · rw [h, Nat.mod_self, Nat.mod_eq_of_lt (by omega)]; omega
  have step : ∀ i, w.val (cyclicNext i) = true → ∃ a, s (.inr (i, true)) = s (.inl (.inl a)) := by
    intro i hi
    obtain ⟨a, ha⟩ := P487.bd_exists D hk (wordRank w (cyclicNext i) true)
    refine ⟨a, ?_⟩
    have hb : ringBase w D E (cyclicNext i) = some (.inl (.inl a)) := by
      rw [ringBase, ite_eq_left hi, ha]; rfl
    have h := hs (.inr (cyclicNext i, false))
    change s (ringNext w D E (.inr (cyclicNext i, false))) =
      s (.inr (cyclicPrev (cyclicNext i), true)) at h
    rw [hprev] at h
    rw [← h]
    simp [ringNext, hi, hb]
  have move : ∀ i, w.val (cyclicNext i) = false → s (.inr (i, true)) = s (.inr (cyclicNext i, true)) := by
    intro i hi
    have h := hs (.inr (cyclicNext i, false))
    change s (ringNext w D E (.inr (cyclicNext i, false))) =
      s (.inr (cyclicPrev (cyclicNext i), true)) at h
    rw [hprev] at h
    rw [← h]
    simp [ringNext, hi]
  by_contra hc
  have all : ∀ r, ¬ ∃ a, s (.inr (cyclicNext^[r] j, true)) = s (.inl (.inl a)) := by
    intro r
    induction r with
    | zero => exact hc
    | succ r ih =>
      rw [Function.iterate_succ_apply']
      cases h : w.val (cyclicNext (cyclicNext^[r] j)) with
      | true => exact absurd (step _ h) ih
      | false => rwa [← move _ h]
  obtain ⟨i, hi⟩ : ∃ i, w.val i = true := by
    have h : 0 < (Finset.univ.filter (fun i => w.val i = true)).card := by rw [w.2]; exact hk
    obtain ⟨i, hi⟩ := Finset.card_pos.1 h
    exact ⟨i, (Finset.mem_filter.1 hi).2⟩
  obtain ⟨r, hr⟩ : ∃ r, cyclicNext (cyclicNext^[r] j) = i := by
    refine ⟨k + l + i.val - j.val - 1, Fin.ext ?_⟩
    rw [← Function.iterate_succ_apply' cyclicNext, cyclic_iterate]
    have := j.isLt
    rw [show j.val + (k + l + i.val - j.val - 1 + 1) = i.val + (k+l) by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt i.isLt]
  exact all r (step _ (hr ▸ hi))

end ring

theorem root_cover {n : ℕ+} (m : MarkedLoop n) (hb : m.start.2 = false) {pair}
    (h : embeddedCut m = some pair) (hp : 0 < pair.1.filling.1) (d : ST1.Dart n) :
    ∃ y, At (ST1.representative m.map) d y ∧ IsCorner (ST1.representative m.map) y ∧
      (Has pair.1 y ∨ Has pair.2 y) := by
  refine ⟨sideOrigin _ (.inl (d, false)), ⟨false, _, rfl⟩, origin_corner _ _, ?_⟩
  unfold embeddedCut at h
  dsimp only at h
  cases he : selectedCut m
      (bluePerimeter (ST1.representative m.map) m.loop)
      (redPerimeter (ST1.representative m.map) m.loop) <;> rw [he] at h
  · simp only [bind, Option.bind] at h; contradiction
  · simp only [bind, Option.bind] at h
    split at h
    · rename_i hex
      cases Option.some.inj h
      have H := hex.choose_spec
      cases hy : hex.choose (.inl (d, false)) with
      | inl a =>
        cases a with
        | inl a => exact .inl (.inl ⟨a, by
            change sideOrigin _ (hex.choose.symm (.inl (.inl a))) = _
            rw [← hy, Equiv.symm_apply_apply]⟩)
        | inr a => exact .inr (.inl ⟨a, by
            change sideOrigin _ (hex.choose.symm (.inl (.inr a))) = _
            rw [← hy, Equiv.symm_apply_apply]⟩)
      | inr p =>
        obtain ⟨i, b⟩ := p
        have hc := P1253.ring_color H hb i b
        have h1 : hex.choose.symm (.inr (i, b)) = .inl (d, false) := by
          rw [← hy, Equiv.symm_apply_apply]
        rw [h1] at hc
        have hbt : b = true := by rw [← hc]; rfl
        subst hbt
        obtain ⟨a, ha⟩ := ring_link H hp i
        rw [h1] at ha
        exact .inl (.inl ⟨a, ha.symm⟩)
    · contradiction

end CriticalFK.P1260
