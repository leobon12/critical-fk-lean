import CriticalFK.P84GlueFace

/-! First-return maps on a cyclic index set, and the ring data obtained by
cutting a map along a ring of triangles. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P84
open Equiv

section
variable {I : Type} [Finite I]

theorem perm_fwd {s : Perm I} (ht : ∀ i j, s.SameCycle i j) {Q : I → Prop}
    (h : ∀ i, Q i → Q (s i)) {j : I} (hj : Q j) (i : I) : Q i := by
  obtain ⟨n, rfl⟩ := (ht j i).exists_nat_pow_eq
  induction n with
  | zero => exact hj
  | succ n ih => rw [pow_succ']; exact h _ ih

theorem perm_bwd {s : Perm I} (ht : ∀ i j, s.SameCycle i j) {Q : I → Prop}
    (h : ∀ i, Q (s i) → Q i) {j : I} (hj : Q j) (i : I) : Q i := by
  by_contra hi
  exact perm_fwd (Q := fun i => ¬ Q i) ht (fun i hi hs => hi (h i hs)) hi j hj

theorem hit {s : Perm I} (ht : ∀ i j, s.SameCycle i j) {c : I → Prop} (hc : ∃ j, c j) (i : I) :
    ∃ n : ℕ, c (s^[n] i) := by
  obtain ⟨j, hj⟩ := hc
  obtain ⟨n, hn⟩ := (ht i j).exists_nat_pow_eq
  exact ⟨n, by rwa [← Perm.coe_pow, hn]⟩

/-- First index with property `c`, starting at `i` and moving by `s`. -/
def fn {s : Perm I} (ht : ∀ i j, s.SameCycle i j) {c : I → Prop} (hc : ∃ j, c j) (i : I) : I :=
  s^[Nat.find (hit ht hc i)] i

variable {s : Perm I} (ht : ∀ i j, s.SameCycle i j) {c : I → Prop} (hc : ∃ j, c j)

theorem fn_mem (i : I) : c (fn ht hc i) := Nat.find_spec (hit ht hc i)

theorem fn_of {i : I} (hi : c i) : fn ht hc i = i := by
  unfold fn
  rw [(Nat.find_eq_zero (hit ht hc i)).mpr hi]; rfl

theorem fn_not {i : I} (hi : ¬ c i) : fn ht hc i = fn ht hc (s i) := by
  unfold fn
  have h := Nat.find_comp_succ (hit ht hc i) (hit ht hc (s i)) hi
  rw [h]; rfl

omit [Finite I] in
include ht in
theorem trans_inv : ∀ i j : I, (s⁻¹).SameCycle i j := fun i j => (ht i j).inv

/-- Last index with property `c` strictly before `i`. -/
def ln (i : I) : I := fn (s := s⁻¹) (trans_inv ht) hc (s⁻¹ i)

theorem ln_mem (i : I) : c (ln ht hc i) := fn_mem (s := s⁻¹) (trans_inv ht) hc _

theorem ln_of {i : I} (hi : c i) : ln ht hc (s i) = i := by
  unfold ln
  rw [show s⁻¹ (s i) = i from s.symm_apply_apply i]
  exact fn_of (s := s⁻¹) _ hc hi

theorem ln_not {i : I} (hi : ¬ c i) : ln ht hc (s i) = ln ht hc i := by
  unfold ln
  rw [show s⁻¹ (s i) = i from s.symm_apply_apply i]
  exact fn_not (s := s⁻¹) _ hc hi

theorem ln_fn (i : I) : ln ht hc (fn ht hc i) = ln ht hc i := by
  obtain ⟨j, hj⟩ := hc
  refine perm_bwd ht (Q := fun i => ln ht ⟨j, hj⟩ (fn ht ⟨j, hj⟩ i) = ln ht ⟨j, hj⟩ i) ?_
    (j := j) (by rw [fn_of ht _ hj]) i
  intro i hi
  by_cases h : c i
  · rw [fn_of ht _ h]
  · rw [fn_not ht _ h, hi, ln_not ht _ h]

theorem fn_ln (i : I) : fn ht hc (s (ln ht hc i)) = fn ht hc i := by
  obtain ⟨j, hj⟩ := hc
  refine perm_fwd ht (Q := fun i => fn ht ⟨j, hj⟩ (s (ln ht ⟨j, hj⟩ i)) = fn ht ⟨j, hj⟩ i) ?_
    (j := s j) (by rw [ln_of ht _ hj]) i
  intro i hi
  by_cases h : c i
  · rw [ln_of ht _ h]
  · rw [ln_not ht _ h, hi, fn_not ht _ h]
end

/-- A map with a distinguished ring of triangles. `F` splits the darts into
the outside and the two links of every ring triangle. -/
structure RingCut (R I Y : Type) where
  a : Perm R
  s : Perm I
  w : I → Bool
  base : I → R
  inj : Function.Injective base
  trans : ∀ i j, s.SameCycle i j
  al : Perm Y
  ph : Perm Y
  F : R ⊕ (I × Bool) ≃ Y
  flip_out : ∀ x, al (F (.inl x)) = F (.inl (a x))
  flip_ring : ∀ i, al (F (.inr (i, true))) = F (.inr (s i, false))
  al_invol : ∀ y, al (al y) = y
  next_same : ∀ i, ph (F (.inr (i, w i))) = F (.inr (i, !w i))
  next_diff : ∀ i, ph (F (.inr (i, !w i))) = F (.inl (base i))
  next_base : ∀ i, ph (F (.inl (base i))) = F (.inr (i, w i))

namespace RingCut
variable {R I Y : Type} [Finite R] [Finite I] (C : RingCut R I Y)

omit [Finite R] [Finite I] in
theorem next_out (x : R) (hx : ∀ i, C.base i ≠ x) : ∃ z, C.ph (C.F (.inl x)) = C.F (.inl z) ∧
    ∀ i, C.base i ≠ z := by
  obtain ⟨y, hy⟩ := C.F.surjective (C.ph (C.F (.inl x)))
  rcases y with z | ⟨i, b⟩
  · refine ⟨z, hy.symm, fun i hi => ?_⟩
    rw [← hi, ← C.next_diff] at hy
    have := C.F.injective (C.ph.injective hy)
    cases this
  · exfalso
    by_cases hb : b = C.w i
    · rw [hb, ← C.next_base] at hy
      exact hx i (Sum.inl.inj (C.F.injective (C.ph.injective hy)))
    · have : b = !C.w i := by revert hb; cases b <;> cases C.w i <;> simp
      rw [this, ← C.next_same] at hy
      cases C.F.injective (C.ph.injective hy)

/-- Outer rotation of the cut map. -/
def pf (x : R) : R :=
  if h : ∃ i, C.base i = x then
    (if hw : C.w h.choose = true then
      C.base (fn C.trans (c := fun i => C.w i = true) ⟨_, hw⟩ (C.s h.choose))
    else C.base (ln C.trans (c := fun i => C.w i ≠ true) ⟨_, hw⟩ h.choose))
  else (C.next_out x (fun i hi => h ⟨i, hi⟩)).choose

theorem pf_true (i : I) (hw : C.w i = true) :
    C.pf (C.base i) = C.base (fn C.trans (c := fun i => C.w i = true) ⟨i, hw⟩ (C.s i)) := by
  have h : ∃ j, C.base j = C.base i := ⟨i, rfl⟩
  have he : h.choose = i := C.inj h.choose_spec
  unfold pf
  rw [dite_eq_left h]
  simp only [he]
  rw [dite_eq_left hw]

theorem pf_false (i : I) (hw : C.w i ≠ true) :
    C.pf (C.base i) = C.base (ln C.trans (c := fun i => C.w i ≠ true) ⟨i, hw⟩ i) := by
  have h : ∃ j, C.base j = C.base i := ⟨i, rfl⟩
  have he : h.choose = i := C.inj h.choose_spec
  unfold pf
  rw [dite_eq_left h]
  simp only [he]
  rw [dite_eq_right hw]

theorem pf_out (x : R) (hx : ∀ i, C.base i ≠ x) :
    C.ph (C.F (.inl x)) = C.F (.inl (C.pf x)) ∧ ∀ i, C.base i ≠ C.pf x := by
  have h : ¬ ∃ j, C.base j = x := fun ⟨i, hi⟩ => hx i hi
  unfold pf
  rw [dite_eq_right h]
  exact (C.next_out x (fun i hi => h ⟨i, hi⟩)).choose_spec

theorem pf_inj : Function.Injective C.pf := by
  intro x y hxy
  by_cases hx : ∃ i, C.base i = x <;> by_cases hy : ∃ i, C.base i = y
  · obtain ⟨i, rfl⟩ := hx
    obtain ⟨j, rfl⟩ := hy
    congr 1
    by_cases hi : C.w i = true <;> by_cases hj : C.w j = true
    · rw [C.pf_true i hi, C.pf_true j hj] at hxy
      have h := congrArg (ln C.trans (c := fun i => C.w i = true) ⟨i, hi⟩) (C.inj hxy)
      rw [ln_fn, ln_fn, ln_of C.trans (c := fun i => C.w i = true) _ hi,
        ln_of C.trans (c := fun i => C.w i = true) _ hj] at h
      exact h
    · rw [C.pf_true i hi, C.pf_false j hj] at hxy
      have h1 := fn_mem C.trans (c := fun i => C.w i = true) ⟨i, hi⟩ (C.s i)
      rw [C.inj hxy] at h1
      exact (ln_mem C.trans (c := fun i => C.w i ≠ true) ⟨j, hj⟩ j h1).elim
    · rw [C.pf_false i hi, C.pf_true j hj] at hxy
      have h1 := fn_mem C.trans (c := fun i => C.w i = true) ⟨j, hj⟩ (C.s j)
      rw [← C.inj hxy] at h1
      exact (ln_mem C.trans (c := fun i => C.w i ≠ true) ⟨i, hi⟩ i h1).elim
    · rw [C.pf_false i hi, C.pf_false j hj] at hxy
      have h := congrArg (fun z => fn C.trans (c := fun i => C.w i ≠ true) ⟨i, hi⟩ (C.s z))
        (C.inj hxy)
      rw [fn_ln, fn_ln, fn_of C.trans (c := fun i => C.w i ≠ true) _ hi,
        fn_of C.trans (c := fun i => C.w i ≠ true) _ hj] at h
      exact h
  · obtain ⟨i, rfl⟩ := hx
    exfalso
    have hy' := (C.pf_out y (fun i hi => hy ⟨i, hi⟩)).2
    rw [← hxy] at hy'
    by_cases hi : C.w i = true
    · exact hy' _ (C.pf_true i hi).symm
    · exact hy' _ (C.pf_false i hi).symm
  · obtain ⟨i, rfl⟩ := hy
    exfalso
    have hx' := (C.pf_out x (fun i hi => hx ⟨i, hi⟩)).2
    rw [hxy] at hx'
    by_cases hi : C.w i = true
    · exact hx' _ (C.pf_true i hi).symm
    · exact hx' _ (C.pf_false i hi).symm
  · have h1 := (C.pf_out x (fun i hi => hx ⟨i, hi⟩)).1
    have h2 := (C.pf_out y (fun i hi => hy ⟨i, hi⟩)).1
    rw [hxy, ← h2] at h1
    exact Sum.inl.inj (C.F.injective (C.ph.injective h1))

def ring : RingData R I where
  a := C.a
  p := Equiv.ofBijective C.pf (Finite.injective_iff_bijective.mp C.pf_inj)
  s := C.s
  w := C.w
  base := C.base
  inj := C.inj
  trans := C.trans
  b i := if h : ∃ i, C.w i = true then C.base (fn C.trans h i) else
    C.base (Classical.choice ⟨i⟩)
  r i := if h : ∃ i, C.w i ≠ true then C.base (ln C.trans h i) else
    C.base (Classical.choice ⟨i⟩)
  b_true i hi := by
    have h : ∃ i, C.w i = true := ⟨i, hi⟩
    rw [dite_eq_left h, dite_eq_left h]
    exact ⟨by rw [fn_of C.trans (c := fun i => C.w i = true) h hi], (C.pf_true i hi).symm⟩
  b_false i hi := by
    split_ifs with h
    · rw [fn_not C.trans (c := fun i => C.w i = true) h (i := i) (by simp [hi])]
    · rfl
  r_false i hi := by
    have hi' : C.w i ≠ true := by simp [hi]
    have h : ∃ i, C.w i ≠ true := ⟨i, hi'⟩
    rw [dite_eq_left h, dite_eq_left h]
    exact ⟨by rw [ln_of C.trans (c := fun i => C.w i ≠ true) h hi'], C.pf_false i hi'⟩
  r_true i hi := by
    split_ifs with h
    · rw [ln_not C.trans (c := fun i => C.w i ≠ true) h (i := i) (by simp [hi])]
    · rfl

theorem F_flip (y : R ⊕ (I × Bool)) : C.F (C.ring.gFlip y) = C.al (C.F y) := by
  rcases y with x | ⟨i, _ | _⟩
  · exact (C.flip_out x).symm
  · change C.F (.inr (C.s⁻¹ i, true)) = _
    have h := C.flip_ring (C.s⁻¹ i)
    rw [show C.s (C.s⁻¹ i) = i from C.s.apply_symm_apply i] at h
    rw [← h, C.al_invol]
  · exact (C.flip_ring i).symm

theorem F_next (y : R ⊕ (I × Bool)) : C.F (C.ring.gNext y) = C.ph (C.F y) := by
  rcases y with x | ⟨i, b⟩
  · by_cases hx : ∃ i, C.base i = x
    · obtain ⟨i, rfl⟩ := hx
      exact (congrArg C.F (C.ring.gNext_base i)).trans (C.next_base i).symm
    · have hx' : ∀ i, C.base i ≠ x := fun i hi => hx ⟨i, hi⟩
      exact (congrArg C.F (C.ring.gNext_out x hx')).trans (C.pf_out x hx').1.symm
  · by_cases hb : b = C.w i
    · subst hb
      exact (congrArg C.F (C.ring.gNext_same i)).trans (C.next_same i).symm
    · have : b = !C.w i := by revert hb; cases b <;> cases C.w i <;> simp
      subst this
      exact (congrArg C.F (C.ring.gNext_diff i)).trans (C.next_diff i).symm

end RingCut
#print axioms RingCut.F_next
end CriticalFK.P84
