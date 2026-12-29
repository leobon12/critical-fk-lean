import CriticalFK.P1335Tree
import CriticalFK.P1253Root
import CriticalFK.P495DartSides
import CriticalFK.P660MixedLaw

/-! P1780: the sphere, cut along a loop: the disk in front, the disk behind, and the triangles of the loop. -/
noncomputable section
open Set Function
open scoped Classical
namespace CriticalFK.P1780
open I01 S03 P490 P1335

/-- The sides of the triangles of the sphere. -/
abbrev T (x : PalmSample) := TutteSide (P1177.sphere x)

/-- One disk of the cut inside of the sphere; `c` is the color of its boundary. -/
structure Half (x : PalmSample) {k : ℕ} (D : Disk k) (c : Bool) (L : Loop x) (j : DiskDart D → T x) : Prop where
  inj : Injective j
  flip : ∀ a, j (diskFlip D a) = tutteFlip _ (j a)
  next : ∀ a, ¬ Slot D a → j (diskNext D a) = tutteNext _ (j a)
  cross : ∀ a, diskCrossed D a ↔ ∃ t, j a = .inl t
  turn : ∀ {β : Type} (s : T x → β), (∀ y, s (tutteNext _ y) = s (tutteFlip _ y)) → ∀ a, s (j (diskNext D a)) = s (j (diskFlip D a))
  color : ∀ a, Slot D a → P70.sideColor _ (j a) = c
  out : ∀ a, Slot D a → ∃ t, tutteNext _ (j a) = .inl t ∧ loopAt x t = L
  off : ∀ t, loopAt x t = L → ∀ a, j a ≠ .inl t

/-- The two disks fill the sphere up to the triangles of the loop; the two sides are not connected without crossing it. -/
structure Split (x : PalmSample) (L : Loop x) {k l : ℕ} (D : Disk k) (E : Disk l) (c : Bool) (j : DiskDart D → T x)
    (i : DiskDart E → T x) : Prop where
  front : Half x D c L j
  back : Half x E (!c) L i
  disj : ∀ a b, j a ≠ i b
  cover : ∀ t, loopAt x t ≠ L → (∃ a, j a = .inl t) ∨ ∃ b, i b = .inl t
  sep : ∃ s : T x → Bool, (∀ y, s (tutteNext _ y) = s (tutteFlip _ y)) ∧
    (∀ y, (∀ t, y = .inl t → loopAt x t ≠ L) → s (tutteFlip _ y) = s y) ∧ (∀ a, s (j a) = c) ∧ (∀ b, s (i b) = !c) ∧
    ∀ t, loopAt x t = L → s (.inl t) = !t.2

section ring
variable {x : PalmSample} {L : Loop x} {s : ST1.Flag (ST4.size x.1)} {h : loopAt x s = L} {k l : ℕ} {w : RingWord k l} {D : Disk k}
  {E : Disk l} {e : T x ≃ RingDart D E}

theorem ring_flip (H : RingInOriginal ⟨x.2.1.1.1, L, s, h⟩ w D E e) (y : T x) : e (tutteFlip (P1177.sphere x) y) = ringFlip D E (e y) := H.1 y
theorem ring_next (H : RingInOriginal ⟨x.2.1.1.1, L, s, h⟩ w D E e) (y : T x) : e (tutteNext (P1177.sphere x) y) = ringNext w D E (e y) := H.2.1 y
theorem ring_cross (H : RingInOriginal ⟨x.2.1.1.1, L, s, h⟩ w D E e) (y : T x) : (∃ t, y = .inl t) ↔ ringCrossed D E (e y) := H.2.2.1 y
theorem ring_pos (H : RingInOriginal ⟨x.2.1.1.1, L, s, h⟩ w D E e) : 0 < k + l := Nat.zero_lt_of_lt H.2.2.2.choose.isLt

theorem ring_loop (H : RingInOriginal ⟨x.2.1.1.1, L, s, h⟩ w D E e) (hb : s.2 = false) (t : ST1.Flag (ST4.size x.1)) :
    loopAt x t = L ↔ ∃ y, e (.inl t) = .inr y := by
  obtain ⟨hf, hn, hx, i, -, hi⟩ := H
  have := (P495.dart_sides (P84.side_facts P70.U3_tutte_of x.2.1.1.1) (Nat.zero_lt_of_lt i.isLt) e ⟨hf, hn, hx⟩ i hi hb).1 t
  rw [← h]; exact this

/-- The side of a dart of the ring. -/
def region (D : Disk k) (E : Disk l) : RingDart D E → Bool
  | .inl (.inl _) => true
  | .inl (.inr _) => false
  | .inr (_, b) => b

theorem region_next (w : RingWord k l) (hkl : 0 < k + l) (y : RingDart D E) : region D E (ringNext w D E y) = region D E (ringFlip D E y) := by
  rcases y with a | ⟨i, b⟩
  · have h1 : region D E (ringFlip D E (.inl a)) = a.isLeft := by rcases a with a | a <;> rfl
    rw [h1]
    unfold ringNext
    dsimp only
    split_ifs with H
    · exact (P84.base_left H.choose_spec).symm
    · rcases a with a | a <;> rfl
  · have h1 : region D E (ringFlip D E (.inr (i, b))) = !b := by cases b <;> rfl
    rw [h1]
    unfold ringNext
    dsimp only
    split_ifs with H
    · rfl
    · obtain ⟨G, -, -, -, -, hG, -, -⟩ := P84.glue_exists hkl w D E
      rw [hG]
      have := P84.base_left (hG i)
      change region D E (.inl (G.base i)) = _
      have h2 : region D E (.inl (G.base i)) = (G.base i).isLeft := by rcases G.base i with a | a <;> rfl
      rw [h2, this]
      revert H; cases b <;> cases w.val i <;> simp

theorem base_step (hkl : 0 < k + l) {a : DiskDart D ⊕ DiskDart E} (h : ∃ i, ringBase w D E i = some (.inl a)) :
    ∃ i, ringBase w D E i = some (.inl (Sum.map (diskNext D) (diskNext E) a)) := by
  obtain ⟨G, -, hp, -, -, hG, -, -⟩ := P84.glue_exists hkl w D E
  obtain ⟨i, hi⟩ := h
  rw [hG] at hi
  obtain rfl := Sum.inl.inj (Option.some.inj hi)
  obtain ⟨m, -, h2⟩ := G.p_base i
  refine ⟨m, ?_⟩
  rw [hG, ← h2, hp]
  rcases G.base i with a | a
  · change some (Sum.inl (Sum.inl (P84.dP D a))) = _; rw [P84.dP_apply]; rfl
  · change some (Sum.inl (Sum.inr (P84.dP E a))) = _; rw [P84.dP_apply]; rfl

theorem slot_left (hkl : 0 < k + l) (m : ℕ) : ∀ {a : DiskDart D}, boundaryDart D m = some a → ∃ i, ringBase w D E i = some (.inl (.inl a)) := by
  induction m with
  | zero => exact fun h => P661.blue_base w D E h
  | succ m ih =>
    intro a ha
    obtain ⟨b, hb⟩ := bd_exists D (pos_of_dart a) m
    obtain rfl : diskNext D b = a := Option.some.inj ((bd_next D hb).symm.trans ha)
    exact base_step hkl (ih hb)

theorem slot_right (hkl : 0 < k + l) (m : ℕ) : ∀ {a : DiskDart E}, boundaryDart E m = some a → ∃ i, ringBase w D E i = some (.inl (.inr a)) := by
  induction m with
  | zero => exact fun h => P661.red_base w D E h
  | succ m ih =>
    intro a ha
    obtain ⟨b, hb⟩ := bd_exists E (pos_of_dart a) m
    obtain rfl : diskNext E b = a := Option.some.inj ((bd_next E hb).symm.trans ha)
    exact base_step hkl (ih hb)

theorem ring_halves (H : RingInOriginal ⟨x.2.1.1.1, L, s, h⟩ w D E e) (hb : s.2 = false) :
    Half x D true L (fun a => e.symm (.inl (.inl a))) ∧ Half x E false L (fun a => e.symm (.inl (.inr a))) := by
  obtain ⟨g1, g2⟩ := P1253.ring_geometry H hb
  have hoff : ∀ t, loopAt x t = L → ∀ a, e.symm (.inl a) ≠ .inl t := by
    intro t ht a ha
    obtain ⟨y, hy⟩ := (ring_loop H hb t).1 ht
    rw [← ha, Equiv.apply_symm_apply] at hy
    cases hy
  have hout : ∀ a, (∃ i, ringBase w D E i = some (.inl a)) → ∃ t, tutteNext _ (e.symm (.inl a)) = .inl t ∧ loopAt x t = L := by
    intro a ha
    have h1 : ∃ y, e (tutteNext _ (e.symm (.inl a))) = .inr y := by
      rw [ring_next H, Equiv.apply_symm_apply]
      unfold ringNext
      dsimp only
      rw [dite_eq_left ha]
      exact ⟨_, rfl⟩
    obtain ⟨y, hy⟩ := h1
    obtain ⟨t, ht⟩ := (ring_cross H (tutteNext _ (e.symm (.inl a)))).2 (by rw [hy]; trivial)
    exact ⟨t, ht, (ring_loop H hb t).2 ⟨y, by rw [← ht, hy]⟩⟩
  have ht := fun {β : Type} (f : T x → β) hf => P1253.ring_turn H f hf
  constructor
  · refine ⟨g1.injective, g1.flip, fun a ha => g1.next a ((P1284.not_slot_iff a).1 ha), g1.crossed, fun f hf a => (ht f hf).1.next a,
      fun a ha => P1284.geometry_rim g1 ha, fun a ha => ?_, fun t ht a => hoff t ht _⟩
    obtain ⟨m, hm⟩ := ha
    exact hout _ (slot_left (ring_pos H) m hm)
  · refine ⟨g2.injective, g2.flip, fun a ha => g2.next a ((P1284.not_slot_iff a).1 ha), g2.crossed, fun f hf a => (ht f hf).2.next a,
      fun a ha => P1284.geometry_rim g2 ha, fun a ha => ?_, fun t ht a => hoff t ht _⟩
    obtain ⟨m, hm⟩ := ha
    exact hout _ (slot_right (ring_pos H) m hm)

theorem ring_sep (H : RingInOriginal ⟨x.2.1.1.1, L, s, h⟩ w D E e) (hb : s.2 = false) :
    ∃ f : T x → Bool, (∀ y, f (tutteNext _ y) = f (tutteFlip _ y)) ∧
      (∀ y, (∀ t, y = .inl t → loopAt x t ≠ L) → f (tutteFlip _ y) = f y) ∧ (∀ a, f (e.symm (.inl (.inl a))) = true) ∧
      (∀ b, f (e.symm (.inl (.inr b))) = false) ∧ ∀ t, loopAt x t = L → f (.inl t) = !t.2 := by
  refine ⟨fun y => region D E (e y), fun y => ?_, fun y hy => ?_, fun a => ?_, fun a => ?_, fun t ht => ?_⟩
  · dsimp only; rw [ring_flip H, ring_next H]; exact region_next w (ring_pos H) _
  · dsimp only
    rw [ring_flip H]
    rcases hq : e y with (a | a) | r
    · rfl
    · rfl
    · obtain ⟨t, rfl⟩ := (ring_cross H y).2 (by rw [hq]; trivial)
      exact absurd ((ring_loop H hb t).2 ⟨r, hq⟩) (hy t rfl)
  · dsimp only; rw [Equiv.apply_symm_apply]; rfl
  · dsimp only; rw [Equiv.apply_symm_apply]; rfl
  · obtain ⟨⟨i, b⟩, hy⟩ := (ring_loop H hb t).1 ht
    have : P70.sideColor (P1177.sphere x) (e.symm (.inr (i, b))) = b := P1253.ring_color H hb i b
    rw [← hy, Equiv.symm_apply_apply] at this
    change region D E (e (.inl t)) = _
    rw [hy]; exact this.symm

theorem ring_cover (H : RingInOriginal ⟨x.2.1.1.1, L, s, h⟩ w D E e) (hb : s.2 = false) (t : ST1.Flag (ST4.size x.1))
    (ht : loopAt x t ≠ L) : (∃ a, e.symm (.inl (.inl a)) = .inl t) ∨ ∃ b, e.symm (.inl (.inr b)) = .inl t := by
  rcases hq : e (.inl t) with (a | a) | r
  · exact .inl ⟨a, by rw [← hq, Equiv.symm_apply_apply]⟩
  · exact .inr ⟨a, by rw [← hq, Equiv.symm_apply_apply]⟩
  · exact absurd ((ring_loop H hb t).2 ⟨r, hq⟩) ht

theorem split_true (H : RingInOriginal ⟨x.2.1.1.1, L, s, h⟩ w D E e) (hb : s.2 = false) :
    Split x L D E true (fun a => e.symm (.inl (.inl a))) (fun a => e.symm (.inl (.inr a))) := by
  obtain ⟨h1, h2⟩ := ring_halves H hb
  exact ⟨h1, h2, fun a b hab => (nomatch e.symm.injective hab), ring_cover H hb, ring_sep H hb⟩

theorem split_false (H : RingInOriginal ⟨x.2.1.1.1, L, s, h⟩ w D E e) (hb : s.2 = false) :
    Split x L E D false (fun a => e.symm (.inl (.inr a))) (fun a => e.symm (.inl (.inl a))) := by
  obtain ⟨h1, h2⟩ := ring_halves H hb
  obtain ⟨f, f1, f2, f3, f4, f5⟩ := ring_sep H hb
  exact ⟨h2, h1, fun a b hab => (nomatch e.symm.injective hab), fun t ht => (ring_cover H hb t ht).symm, f, f1, f2, f4, f3, f5⟩

/-- The perimeters of the ring are those of the loop. -/
theorem ring_perimeters (H : RingInOriginal ⟨x.2.1.1.1, L, s, h⟩ w D E e) (hb : s.2 = false) : blue x L = k ∧ red x L = l := by
  obtain ⟨w', D', E', h'⟩ := P84.cut_exists (P1177.sphere x) (P84.side_facts P70.U3_tutte_of x.2.1.1.1) hb rfl rfl
  obtain ⟨h1, h2⟩ := P84.cut_types h' ⟨e, ⟨H.1, H.2.1, H.2.2.1⟩, H.2.2.2⟩
  rw [← h]
  exact ⟨h1, h2⟩

end ring
end CriticalFK.P1780
