import CriticalFK.P1158Tree
import CriticalFK.P1646Ring
import CriticalFK.P495CutArea

/-! P1766: the central ring of two samples with the same outside. If the ring misses D, its darts correspond one by one, and so do
the ring words and the slots of the two root disks. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1766
open S03 S48 I01 P490 P1158 P659

theorem bool_eq {a b : Bool} (h : a = false ↔ b = false) : a = b := by cases a <;> cases b <;> simp_all

section ring
variable {n m : ℕ+} {M : ST1.Decorated n} {N : ST1.Decorated m} {R : TutteSide M → TutteSide N → Prop}

/-- What is used of a cut at a start. -/
structure CutAt {k l : ℕ} (w : RingWord k l) (A : Disk k) (B : Disk l) (e : TutteSide M ≃ RingDart A B) (t : ST1.Flag n) : Prop where
  pos : 0 < k + l
  flip : ∀ a, e (tutteFlip M a) = ringFlip A B (e a)
  next : ∀ a, e (tutteNext M a) = ringNext w A B (e a)
  cross : ∀ a, (∃ s, a = .inl s) ↔ ringCrossed A B (e a)
  start : e (.inl t) = .inr (⟨0, pos⟩, true)

variable {k l k' l' : ℕ} {w : RingWord k l} {A : Disk k} {B : Disk l} {e : TutteSide M ≃ RingDart A B} {t : ST1.Flag n}
  {w' : RingWord k' l'} {A' : Disk k'} {B' : Disk l'} {e' : TutteSide N ≃ RingDart A' B'} {t' : ST1.Flag m}

/-- The ring dart number j (counted around the ring). -/
def rd (e : TutteSide M ≃ RingDart A B) (hp : 0 < k + l) (j : ℕ) (b : Bool) : TutteSide M := e.symm (.inr (⟨j % (k+l), Nat.mod_lt _ hp⟩, b))

theorem CutAt.rd_flip (H : CutAt w A B e t) (j : ℕ) : tutteFlip M (rd e H.pos j true) = rd e H.pos (j+1) false := by
  apply e.injective
  rw [H.flip]
  simp only [rd, Equiv.apply_symm_apply, ringFlip, cyclicNext, Nat.mod_add_mod]

theorem CutAt.rd_same (H : CutAt w A B e t) {j : ℕ} {b : Bool} (h : w.val ⟨j % (k+l), Nat.mod_lt _ H.pos⟩ = b) :
    tutteNext M (rd e H.pos j b) = rd e H.pos j (!b) := by
  apply e.injective
  rw [H.next]
  simp only [rd, Equiv.apply_symm_apply, ringNext, h, ite_true]

/-- The base comes from the other dart of the ring triangle. -/
theorem CutAt.rd_base (H : CutAt w A B e t) {i : Fin (k+l)} {c : RingDart A B} (h : ringBase w A B i = some c) :
    tutteNext M (rd e H.pos i.val (!w.val i)) = e.symm c := by
  apply e.injective
  rw [H.next]
  have hi : (⟨i.val % (k+l), Nat.mod_lt _ H.pos⟩ : Fin (k+l)) = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  simp only [rd, Equiv.apply_symm_apply, ringNext, hi, h, Option.getD_some]
  rw [ite_eq_right (by cases w.val i <;> simp)]

theorem base_dart (i : Fin (k+l)) : ∃ c, ringBase w A B i = some (.inl c) ∧ ¬ ringCrossed A B (.inl c) := by
  cases h : w.val i with
  | true =>
    obtain ⟨a, ha⟩ := bd_exists A (by have := (P1646.ranks_word w true).lt i h; simp only [ite_true] at this; omega) (wordRank w i true)
    refine ⟨.inl a, ?_, (show Slot A a from ⟨_, ha⟩).uncrossed⟩
    unfold ringBase; rw [ite_eq_left h, ha]; rfl
  | false =>
    obtain ⟨a, ha⟩ := bd_exists B (by have := (P1646.ranks_word w false).lt i h; simp only [Bool.false_eq_true, ite_false] at this; omega)
      ((l - wordRank w i false) % l)
    refine ⟨.inr a, ?_, (show Slot B a from ⟨_, ha⟩).uncrossed⟩
    unfold ringBase; rw [ite_eq_right (by simp [h]), ha]; rfl

/-- The word is read from the map: a base is not crossed. -/
theorem CutAt.word_iff (H : CutAt w A B e t) (j : ℕ) :
    w.val ⟨j % (k+l), Nat.mod_lt _ H.pos⟩ = false ↔ ∃ s, tutteNext M (rd e H.pos j false) = .inl s := by
  constructor
  · intro h
    rw [H.rd_same h, H.cross]
    simp only [rd, Equiv.apply_symm_apply]; trivial
  · intro h
    by_contra hw
    rw [Bool.not_eq_false] at hw
    obtain ⟨c, h1, h2⟩ := base_dart (w := w) (A := A) (B := B) ⟨j % (k+l), Nat.mod_lt _ H.pos⟩
    have h3 := H.rd_base h1
    rw [hw] at h3
    have h4 : rd e H.pos (j % (k+l)) false = rd e H.pos j false := by simp only [rd, Nat.mod_mod]
    change tutteNext M (rd e H.pos (j % (k+l)) false) = _ at h3
    rw [h4] at h3
    rw [h3, H.cross, Equiv.apply_symm_apply] at h
    exact h2 h

variable (H : CutAt w A B e t) (H' : CutAt w' A' B' e' t')
  (one : ∀ a b a' b', R a a' → R b b' → (a = b ↔ a' = b')) (next : ∀ a a', R a a' → R (tutteNext _ a) (tutteNext _ a'))
  (link : ∀ a a', R a a' → ((∃ t, a = .inl t) ↔ ∃ t, a' = .inl t)) (start : R (.inl t) (.inl t'))
  (flip : ∀ j b a', R (rd e H.pos j b) a' → R (tutteFlip _ (rd e H.pos j b)) (tutteFlip _ a'))
include H' one next link start flip

omit one in
/-- The ring darts correspond. -/
theorem ring_rel (j : ℕ) : R (rd e H.pos j true) (rd e' H'.pos j true) ∧ R (rd e H.pos (j+1) false) (rd e' H'.pos (j+1) false) ∧
    w.val ⟨(j+1) % (k+l), Nat.mod_lt _ H.pos⟩ = w'.val ⟨(j+1) % (k'+l'), Nat.mod_lt _ H'.pos⟩ := by
  have up : ∀ j, R (rd e H.pos j true) (rd e' H'.pos j true) → R (rd e H.pos (j+1) false) (rd e' H'.pos (j+1) false) ∧
      w.val ⟨(j+1) % (k+l), Nat.mod_lt _ H.pos⟩ = w'.val ⟨(j+1) % (k'+l'), Nat.mod_lt _ H'.pos⟩ := by
    intro j h
    have h1 := flip j true _ h
    rw [H.rd_flip, H'.rd_flip] at h1
    refine ⟨h1, ?_⟩
    have h2 := (H.word_iff (j+1)).trans ((link _ _ (next _ _ h1)).trans (H'.word_iff (j+1)).symm)
    exact bool_eq h2
  have main : R (rd e H.pos j true) (rd e' H'.pos j true) := by
    induction j with
    | zero =>
      have h1 : rd e H.pos 0 true = .inl t := by
        rw [rd, Equiv.symm_apply_eq, H.start]; simp only [Nat.zero_mod]
      have h2 : rd e' H'.pos 0 true = .inl t' := by
        rw [rd, Equiv.symm_apply_eq, H'.start]; simp only [Nat.zero_mod]
      rw [h1, h2]; exact start
    | succ j ih =>
      obtain ⟨h1, h2⟩ := up j ih
      cases hw : w.val ⟨(j+1) % (k+l), Nat.mod_lt _ H.pos⟩ with
      | false =>
        have h3 := next _ _ h1
        rw [H.rd_same hw, H'.rd_same (h2.symm.trans hw)] at h3
        exact h3
      | true =>
        have hw' := h2.symm.trans hw
        -- through the base
        have two : ∀ {n : ℕ+} {M : ST1.Decorated n} {k l : ℕ} {w : RingWord k l} {A : Disk k} {B : Disk l} {e : TutteSide M ≃ RingDart A B}
            {t : ST1.Flag n} (H : CutAt w A B e t) (j : ℕ), w.val ⟨j % (k+l), Nat.mod_lt _ H.pos⟩ = true →
            tutteNext M (tutteNext M (rd e H.pos j false)) = rd e H.pos j true := by
          intro n M k l w A B e t H j hw
          have h4 : tutteNext M (rd e H.pos j true) = rd e H.pos j false := H.rd_same hw
          have h5 := P70.tutteNext_cube M (rd e H.pos j true)
          rw [h4] at h5
          exact h5
        have h3 := next _ _ (next _ _ h1)
        rw [two H _ hw, two H' _ hw'] at h3
        exact h3
  exact ⟨main, up j main⟩

theorem ring_dvd : k' + l' ∣ k + l := by
  have h1 := (ring_rel H H' next link start flip (k+l)).1
  have h2 := (ring_rel H H' next link start flip 0).1
  have h3 : rd e H.pos (k+l) true = rd e H.pos 0 true := by simp only [rd, Nat.mod_self, Nat.zero_mod]
  have h4 := (one _ _ _ _ h1 h2).1 h3
  have h5 := e'.symm.injective h4
  simp only [Sum.inr.injEq, Prod.mk.injEq, Fin.mk.injEq, and_true, Nat.zero_mod] at h5
  exact Nat.dvd_of_mod_eq_zero h5

omit one in
/-- Every ring dart of the second map has a partner on the first ring. -/
theorem ring_back (j : ℕ) (b : Bool) : ∃ i, R (rd e H.pos i b) (rd e' H'.pos j b) := by
  cases b with
  | true => exact ⟨j, (ring_rel H H' next link start flip j).1⟩
  | false =>
    have h1 := (ring_rel H H' next link start flip (j + (k'+l') - 1)).2.1
    have hp := H'.pos
    have e1 : j + (k'+l') - 1 + 1 = j + (k'+l') := by omega
    have e2 : rd e' H'.pos (j + (k'+l')) false = rd e' H'.pos j false := by simp only [rd, Nat.add_mod_right]
    rw [e1, e2] at h1
    exact ⟨_, h1⟩

theorem flip' (j : ℕ) (b : Bool) (a) (h : R a (rd e' H'.pos j b)) : R (tutteFlip _ a) (tutteFlip _ (rd e' H'.pos j b)) := by
  obtain ⟨i, hi⟩ := ring_back H H' next link start flip j b
  rw [(one _ _ _ _ h hi).2 rfl]
  exact flip i b _ hi

theorem ring_len : k' + l' = k + l :=
  Nat.dvd_antisymm (ring_dvd H H' one next link start flip)
    (ring_dvd (R := fun a b => R b a) H' H (fun a b a' b' h h' => (one a' b' a b h h').symm) (fun a a' h => next a' a h)
      (fun a a' h => (link a' a h).symm) start (fun j b a h => flip' H H' one next link start flip j b a h))

theorem ring_all (j : ℕ) (b : Bool) : R (rd e H.pos j b) (rd e' H'.pos j b) := by
  have hN := ring_len H H' one next link start flip
  cases b with
  | true => exact (ring_rel H H' next link start flip j).1
  | false =>
    have h1 := (ring_rel H H' next link start flip (j + (k+l) - 1)).2.1
    have hp := H.pos
    have e1 : j + (k+l) - 1 + 1 = j + (k+l) := by omega
    rw [e1] at h1
    have e2 : rd e H.pos (j + (k+l)) false = rd e H.pos j false := by simp only [rd, Nat.add_mod_right]
    have e3 : rd e' H'.pos (j + (k+l)) false = rd e' H'.pos j false := by simp only [rd, ← hN, Nat.add_mod_right]
    rwa [e2, e3] at h1

theorem ring_word (i : Fin (k+l)) (j : Fin (k'+l')) (hij : j.val = i.val) : w.val i = w'.val j := by
  have hN := ring_len H H' one next link start flip
  have h1 := (ring_rel H H' next link start flip (i.val + (k+l) - 1)).2.2
  have hp := H.pos
  have hi := i.isLt
  have e1 : i.val + (k+l) - 1 + 1 = i.val + (k+l) := by omega
  have e2 : (⟨(i.val + (k+l) - 1 + 1) % (k+l), Nat.mod_lt _ H.pos⟩ : Fin (k+l)) = i :=
    Fin.ext (by simp only [e1, Nat.add_mod_right, Nat.mod_eq_of_lt hi])
  have e3 : (⟨(i.val + (k+l) - 1 + 1) % (k'+l'), Nat.mod_lt _ H'.pos⟩ : Fin (k'+l')) = j :=
    Fin.ext (by simp only [e1, hN, Nat.add_mod_right, Nat.mod_eq_of_lt hi, hij])
  rwa [e2, e3] at h1

theorem ring_per : k' = k ∧ l' = l := by
  have hN := ring_len H H' one next link start flip
  have hk : k' = k := by
    rw [← w.2, ← w'.2]
    refine Finset.card_bij (fun j _ => Fin.cast hN j) (fun j hj => ?_) (fun a _ b _ h => ?_) fun i hi => ?_
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact (ring_word H H' one next link start flip _ j rfl).trans hj
    · exact Fin.ext (by simpa [Fin.ext_iff] using h)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      refine ⟨Fin.cast hN.symm i, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (ring_word H H' one next link start flip i _ rfl).symm.trans hi
  exact ⟨hk, by omega⟩

/-- The slots of the two root disks correspond. -/
theorem ring_slots : (∀ i a a', boundaryDart A i = some a → boundaryDart A' i = some a' →
      R (e.symm (.inl (.inl a))) (e'.symm (.inl (.inl a')))) ∧
    ∀ i a a', boundaryDart B i = some a → boundaryDart B' i = some a' →
      R (e.symm (.inl (.inr a))) (e'.symm (.inl (.inr a'))) := by
  have hw := ring_word H H' one next link start flip
  have ha := ring_all H H' one next link start flip
  obtain ⟨hk, hl⟩ := ring_per H H' one next link start flip
  subst hk hl
  obtain rfl : w = w' := Subtype.ext (funext fun i => hw i i rfl)
  have base : ∀ {i c c'}, ringBase w A B i = some c → ringBase w A' B' i = some c' → R (e.symm c) (e'.symm c') := by
    intro i c c' h h'
    rw [← H.rd_base h, ← H'.rd_base h']
    exact next _ _ (ha _ _)
  constructor
  · intro i a a' h h'
    have hp := pos_of_dart a
    obtain ⟨j, h1, h2⟩ := (P1646.ranks_word w true).surj (i % k') (Nat.mod_lt _ hp)
    refine base (i := j) ?_ ?_
    · unfold ringBase; rw [ite_eq_left h1, h2, P160.boundary_mod, h]; rfl
    · unfold ringBase; rw [ite_eq_left h1, h2, P160.boundary_mod, h']; rfl
  · intro i a a' h h'
    have hp := pos_of_dart a
    have hm := Nat.mod_lt i hp
    obtain ⟨j, h1, h2⟩ := (P1646.ranks_word w false).surj ((l' - i % l') % l') (Nat.mod_lt _ hp)
    have h3 : (l' - (l' - i % l') % l') % l' = i % l' := by
      rcases Nat.eq_zero_or_pos (i % l') with h0 | h0
      · rw [h0]; simp
      · rw [Nat.mod_eq_of_lt (show l' - i % l' < l' by omega), show l' - (l' - i % l') = i % l' by omega, Nat.mod_mod]
    refine base (i := j) ?_ ?_
    · unfold ringBase; rw [ite_eq_right (by simp [h1]), h2, h3, P160.boundary_mod, h]; rfl
    · unfold ringBase; rw [ite_eq_right (by simp [h1]), h2, h3, P160.boundary_mod, h']; rfl
end ring

end CriticalFK.P1766
