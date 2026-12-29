import CriticalFK.P1328Gap1
import CriticalFK.P661Root
import CriticalFK.P874Ring
import CriticalFK.P160Incidence

/-! P1253: both disks of the central ring cut carry the full embedded-disk geometry. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P1253
open I01 S03 P490

section ring
variable {n : ℕ+} {m : MarkedLoop n} {k l : ℕ} {w : RingWord k l} {D : Disk k} {E : Disk l}
  {e : TutteSide (ST1.representative m.map) ≃ RingDart D E}

/-- A function on the original sides which is constant at vertices restricts to both disks. -/
theorem ring_turn (H : RingInOriginal m w D E e) {β : Type}
    (s : TutteSide (ST1.representative m.map) → β)
    (hs : ∀ x, s (tutteNext _ x) = s (tutteFlip _ x)) :
    Turn ⟨k, D⟩ (fun a => s (e.symm (.inl (.inl a)))) ∧
      Turn ⟨l, E⟩ (fun a => s (e.symm (.inl (.inr a)))) := by
  obtain ⟨hf, hn, -, i, -, -⟩ := H
  obtain ⟨G, ha, hp, -, -, -, hgf, hgn⟩ :=
    P84.glue_exists (Nat.zero_lt_of_lt i.isLt) w D E
  have hG : ∀ y : G.Y, s (e.symm (G.gFlip y)) = s (e.symm (G.gNext y)) := by
    intro y
    have h1 : e.symm (ringFlip D E y) = tutteFlip _ (e.symm y) := by
      rw [Equiv.symm_apply_eq, hf, Equiv.apply_symm_apply]
    have h2 : e.symm (ringNext w D E y) = tutteNext _ (e.symm y) := by
      rw [Equiv.symm_apply_eq, hn, Equiv.apply_symm_apply]
    rw [hgf, hgn, h1, h2, hs]
  have hr := P1328.ring_restrict G (f := fun y => s (e.symm y)) hG
  rw [ha, hp] at hr
  constructor
  · intro a
    have h := hr (.inl (diskFlip D a))
    change s (e.symm (.inl (.inl (P84.dA D _)))) = s (e.symm (.inl (.inl (P84.dP D _)))) at h
    rw [P84.dA_apply, P84.dP_apply, P490.flip_flip] at h
    exact h.symm
  · intro a
    have h := hr (.inr (diskFlip E a))
    change s (e.symm (.inl (.inr (P84.dA E _)))) = s (e.symm (.inl (.inr (P84.dP E _)))) at h
    rw [P84.dA_apply, P84.dP_apply, P490.flip_flip] at h
    exact h.symm

theorem color_end {M : ST1.Decorated n} (x : TutteSide M) :
    P70.sideColor M (tutteNext M x) = P70.sideColor M (tutteFlip M x) := by
  have h := P656.color_turn (M := M) (tutteFlip M x)
  rwa [P70.tutteFlip_involutive] at h

/-- The colour of the initial vertex of a ring dart is its second index. -/
theorem ring_color (H : RingInOriginal m w D E e) (hb : m.start.2 = false) (i : Fin (k+l)) :
    ∀ b, P70.sideColor _ (e.symm (.inr (i, b))) = b := by
  obtain ⟨hf, hn, hc, i₀, hi, h0⟩ := H
  have hx : ∀ y : Fin (k+l) × Bool, ∃ t, e.symm (.inr y) = .inl t := fun y =>
    (hc _).2 (by rw [Equiv.apply_symm_apply]; trivial)
  have hfl : ∀ i, e.symm (.inr (cyclicNext i, false)) = tutteFlip _ (e.symm (.inr (i, true))) := by
    intro i
    rw [Equiv.symm_apply_eq, hf, Equiv.apply_symm_apply]; rfl
  have hne : ∀ i, P70.sideColor _ (e.symm (.inr (i, !(w.val i)))) =
      !P70.sideColor _ (e.symm (.inr (i, w.val i))) := by
    intro i
    have h1 : e.symm (.inr (i, !(w.val i))) = tutteNext _ (e.symm (.inr (i, w.val i))) := by
      rw [Equiv.symm_apply_eq, hn, Equiv.apply_symm_apply]
      exact (ite_eq_left rfl).symm
    obtain ⟨t, ht⟩ := hx (i, w.val i)
    have h2 := (P70.sideColor_flip _ _).2 ⟨t, ht⟩
    rw [h1, color_end]
    revert h2
    generalize P70.sideColor _ (e.symm (.inr (i, w.val i))) = a
    generalize P70.sideColor _ (tutteFlip _ (e.symm (.inr (i, w.val i)))) = b
    cases a <;> cases b <;> simp
  have both : ∀ i b, P70.sideColor _ (e.symm (.inr (i, b))) = b →
      ∀ b', P70.sideColor _ (e.symm (.inr (i, b'))) = b' := by
    intro i b hb b'
    have h := hne i
    cases hw : w.val i <;> rw [hw] at h <;> cases b <;> cases b' <;> simp_all
  refine cyclic_ind (Q := fun i => ∀ b, P70.sideColor _ (e.symm (.inr (i, b))) = b) hi
    (both _ true ?_) (fun i ih => both _ false ?_) i
  · rw [← h0, Equiv.symm_apply_apply]
    simp [P70.sideColor, hb]
  · obtain ⟨t, ht⟩ := hx (i, true)
    have h2 := (P70.sideColor_flip _ _).2 ⟨t, ht⟩
    rw [ih true, ← hfl] at h2
    simpa using h2.symm

/-- The colour of a base of the ring is the letter of its slot. -/
theorem base_color (H : RingInOriginal m w D E e) (hb : m.start.2 = false) {i : Fin (k+l)}
    {a : DiskDart D ⊕ DiskDart E} (hi : ringBase w D E i = some (.inl a)) :
    P70.sideColor _ (e.symm (.inl a)) = w.val i := by
  have h1 : e.symm (.inl a) = tutteNext _ (e.symm (.inr (i, !(w.val i)))) := by
    rw [Equiv.symm_apply_eq, H.2.1, Equiv.apply_symm_apply]
    simp [ringNext, hi]
  obtain ⟨t, ht⟩ := (H.2.2.1 (e.symm (.inr (i, !(w.val i))))).2
    (by rw [Equiv.apply_symm_apply]; trivial)
  have h2 := (P70.sideColor_flip _ _).2 ⟨t, ht⟩
  rw [ring_color H hb, ← color_end, ← h1] at h2
  revert h2
  generalize P70.sideColor _ (e.symm (.inl a)) = c
  cases c <;> cases w.val i <;> simp

/-- One coloured slot gives the colour of the whole rim. -/
theorem rim_color {M : ST1.Decorated n} (A : EmbeddedDisk M)
    (hflip : ∀ a, A.dart (diskFlip A.filling.2 a) = tutteFlip M (A.dart a))
    (hcross : ∀ a, diskCrossed A.filling.2 a ↔ ∃ t, A.dart a = .inl t)
    (ht : Turn A.filling (fun a => P70.sideColor M (A.dart a)))
    (h0 : ∀ a, boundaryDart A.filling.2 0 = some a → P70.sideColor M (A.dart a) = A.blue) :
    ∀ i a, boundaryDart A.filling.2 i = some a → P70.sideColor M (A.dart a) = A.blue := by
  intro i
  induction i with
  | zero => exact h0
  | succ i ih =>
    intro a ha
    obtain ⟨b, hb⟩ := bd_exists A.filling.2 (pos_of_dart a) i
    have hn := bd_next A.filling.2 hb
    obtain rfl : diskNext A.filling.2 b = a := Option.some.inj (hn.symm.trans ha)
    have h1 := ht (diskFlip A.filling.2 b)
    dsimp only at h1
    rw [P490.flip_flip, hflip] at h1
    rw [h1, ← ih b hb]
    by_contra hne
    exact (show Slot A.filling.2 b from ⟨i, hb⟩).uncrossed
      ((hcross b).2 ((P70.sideColor_flip M _).1 (Ne.symm hne)))

/-- Colour clause of `DiskGeometry` from the colour of the rim. -/
theorem geometry_of {M : ST1.Decorated n} (A : EmbeddedDisk M)
    (hinj : Function.Injective A.dart)
    (hflip : ∀ a, A.dart (diskFlip A.filling.2 a) = tutteFlip M (A.dart a))
    (hnext : ∀ a, (∀ i < A.filling.1, boundaryDart A.filling.2 i ≠ some a) →
      A.dart (diskNext A.filling.2 a) = tutteNext M (A.dart a))
    (hcross : ∀ a, diskCrossed A.filling.2 a ↔ ∃ t, A.dart a = .inl t)
    (ho : Turn A.filling (fun a => sideOrigin M (A.dart a)))
    (ht : Turn A.filling (fun a => P70.sideColor M (A.dart a)))
    (h0 : ∀ a, boundaryDart A.filling.2 0 = some a → P70.sideColor M (A.dart a) = A.blue) :
    P506.DiskGeometry A := by
  refine ⟨hinj, hflip, hnext, hcross, ho, ?_⟩
  intro i a ha
  have hc := rim_color A hflip hcross ht h0 i a ha
  cases he : A.dart a with
  | inl t => exact ((show Slot A.filling.2 a from ⟨i, ha⟩).uncrossed ((hcross a).2 ⟨t, he⟩)).elim
  | inr q =>
    refine ⟨q, rfl, ?_⟩
    rw [he] at hc
    change (!(triangleFlag M q).2) = A.blue at hc
    rw [← hc, Bool.not_not]

theorem ring_geometry (H : RingInOriginal m w D E e) (hb : m.start.2 = false) :
    P506.DiskGeometry (M := ST1.representative m.map)
      ⟨⟨k,D⟩, fun a => e.symm (.inl (.inl a)), m.start, true⟩ ∧
    P506.DiskGeometry (M := ST1.representative m.map)
      ⟨⟨l,E⟩, fun a => e.symm (.inl (.inr a)), m.start, false⟩ := by
  have ho := ring_turn H (sideOrigin _) (P490.origin_end _)
  have hc := ring_turn H (P70.sideColor _) color_end
  have hf : ∀ y, e.symm (ringFlip D E y) = tutteFlip _ (e.symm y) := by
    intro y; rw [Equiv.symm_apply_eq, H.1, Equiv.apply_symm_apply]
  have hn : ∀ y, e.symm (ringNext w D E y) = tutteNext _ (e.symm y) := by
    intro y; rw [Equiv.symm_apply_eq, H.2.1, Equiv.apply_symm_apply]
  have hx : ∀ y, ringCrossed D E y ↔ ∃ t, e.symm y = .inl t := by
    intro y
    have h := H.2.2.1 (e.symm y)
    rw [Equiv.apply_symm_apply] at h
    exact h.symm
  constructor
  · refine geometry_of _ ?_ (fun a => hf (.inl (.inl a))) ?_ (fun a => hx (.inl (.inl a)))
      ho.1 hc.1 ?_
    · intro a b h
      exact Sum.inl.inj (Sum.inl.inj (e.symm.injective h))
    · intro a ha
      have h1 : ringNext w D E (.inl (.inl a)) = .inl (.inl (diskNext D a)) := by
        refine dite_eq_right ?_
        rintro ⟨i, hi⟩
        exact ((P1284.not_slot_iff a).2 ha) ⟨_, (P160.base_left hi).2⟩
      exact (congrArg e.symm h1).symm.trans (hn _)
    · intro a ha
      obtain ⟨i, hi⟩ := P661.blue_base w D E ha
      exact (base_color H hb hi).trans (P160.base_left hi).1
  · refine geometry_of _ ?_ (fun a => hf (.inl (.inr a))) ?_ (fun a => hx (.inl (.inr a)))
      ho.2 hc.2 ?_
    · intro a b h
      exact Sum.inr.inj (Sum.inl.inj (e.symm.injective h))
    · intro a ha
      have h1 : ringNext w D E (.inl (.inr a)) = .inl (.inr (diskNext E a)) := by
        refine dite_eq_right ?_
        rintro ⟨i, hi⟩
        exact ((P1284.not_slot_iff a).2 ha) ⟨_, (P160.base_right hi).2⟩
      exact (congrArg e.symm h1).symm.trans (hn _)
    · intro a ha
      obtain ⟨i, hi⟩ := P661.red_base w D E ha
      exact (base_color H hb hi).trans (P160.base_right hi).1

end ring

/-- Both root disks selected by `embeddedCut` have the incidences of an embedded disk. -/
theorem embeddedCut_geometry {n : ℕ+} (m : MarkedLoop n) (hb : m.start.2 = false) {pair}
    (h : embeddedCut m = some pair) :
    P506.DiskGeometry pair.1 ∧ P506.DiskGeometry pair.2 := by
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
      exact ring_geometry hex.choose_spec hb
    · contradiction

#print axioms embeddedCut_geometry
end CriticalFK.P1253
