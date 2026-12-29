import CriticalFK.P1780Read
import CriticalFK.P1335Plan

/-! P1780: the cut at a loop other than the marked one: exactly one code for each start, and what is read in front depends on the
front disk with its dart only (`P1335.Gap4`). -/
noncomputable section
open Set Function
open scoped Classical
namespace CriticalFK.P1780
open I01 S03 P490 P1335

section unique
variable {x : PalmSample} {L : Loop x} {s : ST1.Flag (ST4.size x.1)} {h : loopAt x s = L}

/-- Two identifications with one ring agree. -/
theorem ident_unique {k l : ℕ} {w : RingWord k l} {D : Disk k} {E : Disk l} {e e' : T x ≃ RingDart D E}
    (H : RingInOriginal ⟨x.2.1.1.1, L, s, h⟩ w D E e) (H' : RingInOriginal ⟨x.2.1.1.1, L, s, h⟩ w D E e') : e = e' := by
  have hf : ∀ z, e z = e' z → e (tutteFlip _ z) = e' (tutteFlip _ z) := fun z hz => by rw [ring_flip H, ring_flip H', hz]
  have hn : ∀ z, e z = e' z → e (tutteNext _ z) = e' (tutteNext _ z) := fun z hz => by rw [ring_next H, ring_next H', hz]
  have h0 : e (.inl s) = e' (.inl s) := by
    obtain ⟨i, hi, h1⟩ := H.2.2.2
    obtain ⟨i', hi', h1'⟩ := H'.2.2.2
    obtain rfl : i = i' := Fin.ext (hi.trans hi'.symm)
    exact h1.trans h1'.symm
  refine Equiv.ext fun y => ?_
  have hc : P84.Conn (tutteFlip (P1177.sphere x)) (tutteNext (P1177.sphere x)) := (P84.side_facts P70.U3_tutte_of x.2.1.1.1).conn
  refine (hc (.inl s) y (fun z => e z = e' z) fun z => ⟨⟨fun hz => ?_, hf z⟩, fun hz => ?_, hn z⟩).mp h0
  · have := hf _ hz
    have hz' : tutteFlip (P1177.sphere x) (tutteFlip (P1177.sphere x) z) = z := flip_flip' z
    rwa [hz'] at this
  · have := hn _ (hn _ hz)
    have hz' : tutteNext (P1177.sphere x) (tutteNext (P1177.sphere x) (tutteNext (P1177.sphere x) z)) = z := P70.tutteNext_cube _ z
    rwa [hz'] at this

/-- Two cuts with one start are equal. -/
theorem ring_unique {k l k' l' : ℕ} {w : RingWord k l} {w' : RingWord k' l'} {D : Disk k} {E : Disk l} {D' : Disk k'} {E' : Disk l'}
    {e : T x ≃ RingDart D E} {e' : T x ≃ RingDart D' E'} (H : RingInOriginal ⟨x.2.1.1.1, L, s, h⟩ w D E e)
    (H' : RingInOriginal ⟨x.2.1.1.1, L, s, h⟩ w' D' E' e') (P : ∀ (k l : ℕ) (D : Disk k) (E : Disk l), (T x ≃ RingDart D E) → Prop)
    (h0 : P k l D E e) : P k' l' D' E' e' := by
  have c1 : P84.Cut (tutteFlip (P1177.sphere x)) (tutteNext (P1177.sphere x)) (P84.linkSide (P1177.sphere x)) (.inl s) w D E :=
    ⟨e, ⟨H.1, H.2.1, H.2.2.1⟩, H.2.2.2⟩
  have c2 : P84.Cut (tutteFlip (P1177.sphere x)) (tutteNext (P1177.sphere x)) (P84.linkSide (P1177.sphere x)) (.inl s) w' D' E' :=
    ⟨e', ⟨H'.1, H'.2.1, H'.2.2.1⟩, H'.2.2.2⟩
  obtain ⟨rfl, rfl⟩ := P84.cut_types c1 c2
  obtain ⟨rfl, rfl, rfl⟩ := P84.cut_unique c1 c2
  obtain rfl := ident_unique H H'
  exact h0

end unique

/-- The code read from the place of the marked flag. -/
def codeAt {x : PalmSample} {k l : ℕ} {D : Disk k} {E : Disk l} (e : T x ≃ RingDart D E) : Option (Code × ℕ × ℕ) :=
  match e (.inl x.2.2) with
  | .inl (.inl a) => some ((true, ⟨k, D, a⟩), l, diskVolume E)
  | .inl (.inr a) => some ((false, ⟨l, E, a⟩), k, diskVolume D)
  | .inr _ => none

/-- A cut is an identification with a ring, and its code is the one of the marked flag. -/
theorem cut_iff {x : PalmSample} {L : Loop x} {s : ST1.Flag (ST4.size x.1)} (h : loopAt x s = L) (hb : s.2 = false) (t : Code × ℕ × ℕ) :
    Cut x L s t.1 t.2.1 t.2.2 ↔ ∃ (k l : ℕ) (w : RingWord k l) (D : Disk k) (E : Disk l) (e : T x ≃ RingDart D E),
      RingInOriginal ⟨x.2.1.1.1, L, s, h⟩ w D E e ∧ codeAt e = some t := by
  constructor
  · obtain ⟨⟨c, k, D, a⟩, l, v⟩ := t
    rintro ⟨_, _, E, hE, ⟨hc, w, e, H, he⟩ | ⟨hc, w, e, H, he⟩⟩
    · change c = true at hc
      change diskVolume E = v at hE
      refine ⟨k, l, w, D, E, e, H, ?_⟩
      unfold codeAt
      rw [he, hc, ← hE]
    · change c = false at hc
      change diskVolume E = v at hE
      refine ⟨l, k, w, E, D, e, H, ?_⟩
      unfold codeAt
      rw [he, hc, ← hE]
  · rintro ⟨k', l', w, D', E', e, H, he⟩
    unfold codeAt at he
    rcases ha : e (.inl x.2.2) with (a | a) | y <;> rw [ha] at he
    · rw [← Option.some.inj he]
      have H' : Cut x L s (true, ⟨k', D', a⟩) l' (diskVolume E') := ⟨h, hb, E', rfl, Or.inl ⟨rfl, w, e, H, ha⟩⟩
      exact H'
    · rw [← Option.some.inj he]
      have H' : Cut x L s (false, ⟨l', E', a⟩) k' (diskVolume D') := ⟨h, hb, D', rfl, Or.inr ⟨rfl, w, e, H, ha⟩⟩
      exact H'
    · cases he

theorem cut_unique_code {x : PalmSample} {L : Loop x} (hL : L ≠ center x) {s} (h : loopAt x s = L) (hb : s.2 = false) :
    ∃! t : Code × ℕ × ℕ, Cut x L s t.1 t.2.1 t.2.2 := by
  obtain ⟨w, D, E, e, he, hi⟩ := P84.cut_exists (P1177.sphere x) (P84.side_facts P70.U3_tutte_of x.2.1.1.1) hb rfl rfl
  have H : RingInOriginal ⟨x.2.1.1.1, L, s, h⟩ w D E e := ⟨he.flip, he.face, he.cross, hi⟩
  obtain ⟨t, ht⟩ : ∃ t, codeAt (x := x) e = some t := by
    unfold codeAt
    split
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
    · rename_i y hy
      exact absurd ((ring_loop H hb _).2 ⟨y, hy⟩).symm hL
  refine ⟨t, (cut_iff h hb t).2 ⟨_, _, w, D, E, e, H, ht⟩, fun t' h' => ?_⟩
  obtain ⟨k', l', w', D', E', e', H', ht'⟩ := (cut_iff h hb t').1 h'
  have := ring_unique H H' (fun _ _ _ _ e => codeAt (x := x) e = some t) ht
  exact Option.some.inj (ht'.symm.trans this)

/-- What a cut gives: the two disks inside of the sphere, with their perimeters. -/
theorem cut_split {x : PalmSample} {L : Loop x} {s c l v} (H : Cut x L s c l v) : ∃ (E : Disk l) (j : DiskDart c.2.2.1 → T x)
    (i : DiskDart E → T x), Split x L c.2.2.1 E c.1 j i ∧ j c.2.2.2 = .inl x.2.2 ∧ near x L = c.2.1 ∧ far x L = l ∧ vol x L = v := by
  obtain ⟨b, k, D, a⟩ := c
  obtain ⟨h, hb, E, hE, ⟨hc, w, e, H, he⟩ | ⟨hc, w, e, H, he⟩⟩ := H
  · dsimp only at hc he w e H
    subst hc
    have S := split_true H hb
    have hd : e.symm (.inl (.inl a)) = .inl x.2.2 := by rw [← he, Equiv.symm_apply_apply]
    obtain ⟨p1, p2⟩ := ring_perimeters H hb
    have hn := (S.nearBlue hd).2 rfl
    exact ⟨E, _, _, S, hd, (ite_eq_left hn).trans p1, (ite_eq_left hn).trans p2, (S.volume hd).trans hE⟩
  · dsimp only at hc he w e H
    subst hc
    have S := split_false H hb
    have hd : e.symm (.inl (.inr a)) = .inl x.2.2 := by rw [← he, Equiv.symm_apply_apply]
    obtain ⟨p1, p2⟩ := ring_perimeters H hb
    have hn : ¬ NearBlue x L := fun hn => Bool.false_ne_true ((S.nearBlue hd).1 hn)
    exact ⟨E, _, _, S, hd, (ite_eq_right hn).trans p2, (ite_eq_right hn).trans p1, (S.volume hd).trans hE⟩

/-- **The cut at a loop, and what is read in front of it.** -/
theorem Gap4_of : CriticalFK.P1335.Gap4 := by
  refine ⟨fun x L hL => ⟨?_, fun s h hb => cut_unique_code hL h hb⟩, ?_⟩
  · refine Eq.trans ?_ (P85.starts_card (P1177.sphere x) L)
    unfold P85.starts
    congr 1
  · refine ⟨fun c => if h : ∃ q : (x : PalmSample) × Loop x, ∃ s l v, Cut q.1 q.2 s c l v then
      (h.choose.1.2.2.2, nearRead h.choose.1 h.choose.2) else (false, ((false, 0), (0, 0), 0)), fun x L s c l v H => ?_⟩
    obtain ⟨E, j, i, S, hd, h1, h2, h3⟩ := cut_split H
    refine ⟨?_, h1, h2, h3⟩
    have hex : ∃ q : (x : PalmSample) × Loop x, ∃ s l v, Cut q.1 q.2 s c l v := ⟨⟨x, L⟩, s, l, v, H⟩
    obtain ⟨s', l', v', H'⟩ := hex.choose_spec
    obtain ⟨E', j', i', S', hd', h1', -, -⟩ := cut_split H'
    refine (read_same S S' hd hd' (h1.trans h1'.symm)).trans ?_
    beta_reduce
    rw [dite_eq_left hex]

end CriticalFK.P1780
#print axioms CriticalFK.P1780.Gap4_of
