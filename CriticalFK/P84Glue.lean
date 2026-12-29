import CriticalFK.P84Cycles

/-! The ring gluing on abstract permutation maps. `R` carries the darts outside
the ring with their edge flip `a` and outer rotation `p`; `I` indexes the ring
triangles cyclically; a true letter is a blue base. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P84
open Equiv

structure RingData (R I : Type) where
  a : Perm R
  p : Perm R
  s : Perm I
  w : I → Bool
  base : I → R
  inj : Function.Injective base
  b : I → R
  r : I → R
  b_true : ∀ i, w i = true → b i = base i ∧ b (s i) = p (base i)
  b_false : ∀ i, w i = false → b (s i) = b i
  r_false : ∀ i, w i = false → r (s i) = base i ∧ p (base i) = r i
  r_true : ∀ i, w i = true → r (s i) = r i
  trans : ∀ i j, s.SameCycle i j

namespace RingData
variable {R I : Type} (G : RingData R I)

abbrev Y (_ : RingData R I) := R ⊕ (I × Bool)

def gFlip : G.Y → G.Y
  | .inl x => .inl (G.a x)
  | .inr (i, false) => .inr (G.s⁻¹ i, true)
  | .inr (i, true) => .inr (G.s i, false)

def gNext : G.Y → G.Y
  | .inr (i, c) => if c = G.w i then .inr (i, !c) else .inl (G.base i)
  | .inl x => if H : ∃ i, G.base i = x then .inr (H.choose, G.w H.choose) else .inl (G.p x)

theorem gNext_base (i : I) : G.gNext (.inl (G.base i)) = .inr (i, G.w i) := by
  have H : ∃ j, G.base j = G.base i := ⟨i, rfl⟩
  have h : H.choose = i := G.inj H.choose_spec
  change (if H : ∃ j, G.base j = G.base i then
    (Sum.inr (H.choose, G.w H.choose) : G.Y) else .inl (G.p (G.base i))) = _
  rw [dite_eq_left H, h]

theorem gNext_out (x : R) (h : ∀ i, G.base i ≠ x) : G.gNext (.inl x) = .inl (G.p x) := by
  have H : ¬ ∃ j, G.base j = x := fun ⟨i, hi⟩ => h i hi
  exact dite_eq_right H

theorem gNext_same (i : I) : G.gNext (.inr (i, G.w i)) = .inr (i, !G.w i) := ite_eq_left rfl
theorem gNext_diff (i : I) : G.gNext (.inr (i, !G.w i)) = .inl (G.base i) := by
  exact ite_eq_right (by cases G.w i <;> simp)

theorem s_inv (i : I) : G.s (G.s⁻¹ i) = i := G.s.apply_symm_apply i

theorem ind_fwd [Finite I] {Q : I → Prop} (h : ∀ i, Q i → Q (G.s i)) {j : I} (hj : Q j) (i : I) : Q i := by
  obtain ⟨n, rfl⟩ := (G.trans j i).exists_nat_pow_eq
  induction n with
  | zero => exact hj
  | succ n ih => rw [pow_succ']; exact h _ ih

theorem ind_bwd [Finite I] {Q : I → Prop} (h : ∀ i, Q (G.s i) → Q i) {j : I} (hj : Q j) (i : I) : Q i := by
  by_contra hi
  exact ind_fwd (Q := fun i => ¬ Q i) G (fun i hi hs => hi (h i hs)) hi j hj

theorem b_mem [Finite I] (hb : ∃ j, G.w j = true) (i : I) : ∃ j, G.w j = true ∧ G.b i = G.base j := by
  obtain ⟨j, hj⟩ := hb
  refine G.ind_bwd (Q := fun i => ∃ j, G.w j = true ∧ G.b i = G.base j) ?_
    ⟨j, hj, (G.b_true j hj).1⟩ i
  rintro i ⟨k, hk, he⟩
  cases hw : G.w i
  · exact ⟨k, hk, (G.b_false i hw).symm.trans he⟩
  · exact ⟨i, hw, (G.b_true i hw).1⟩

theorem r_mem [Finite I] (hb : ∃ j, G.w j = false) (i : I) : ∃ j, G.w j = false ∧ G.r i = G.base j := by
  obtain ⟨j, hj⟩ := hb
  refine G.ind_fwd (Q := fun i => ∃ j, G.w j = false ∧ G.r i = G.base j) ?_
    (j := G.s j) ⟨j, hj, (G.r_false j hj).1⟩ i
  rintro i ⟨k, hk, he⟩
  cases hw : G.w i
  · exact ⟨i, hw, (G.r_false i hw).1⟩
  · exact ⟨k, hk, (G.r_true i hw).trans he⟩

/-- The outer rotation preserves the color of a base. -/
theorem p_base [Finite I] (i : I) : ∃ j, G.w j = G.w i ∧ G.p (G.base i) = G.base j := by
  cases hw : G.w i
  · obtain ⟨j, hj, he⟩ := G.r_mem ⟨i, hw⟩ i
    exact ⟨j, hj, (G.r_false i hw).2.trans he⟩
  · obtain ⟨j, hj, he⟩ := G.b_mem ⟨i, hw⟩ (G.s i)
    exact ⟨j, hj, (G.b_true i hw).2.symm.trans he⟩

theorem p_out [Finite I] (x : R) (h : ∀ i, G.base i ≠ x) (i : I) : G.base i ≠ G.p x := by
  intro he
  let q : I → I := fun i => (G.p_base i).choose
  have hq : ∀ i, G.p (G.base i) = G.base (q i) := fun i => (G.p_base i).choose_spec.2
  have hi : Function.Injective q := fun i j hij =>
    G.inj (G.p.injective ((hq i).trans ((congrArg G.base hij).trans (hq j).symm)))
  obtain ⟨j, hj⟩ := (Finite.injective_iff_surjective.mp hi) i
  exact h j (G.p.injective ((hq j).trans ((congrArg G.base hj).trans he)))

theorem gFlip_invol : Function.Involutive G.gFlip ↔ Function.Involutive G.a := by
  constructor
  · intro h x
    exact Sum.inl.inj (h (.inl x))
  · rintro h (x | ⟨i, _ | _⟩)
    · exact congrArg Sum.inl (h x)
    · change (Sum.inr (G.s (G.s⁻¹ i), false) : G.Y) = _
      rw [G.s_inv]
    · change (Sum.inr (G.s⁻¹ (G.s i), true) : G.Y) = _
      rw [show G.s⁻¹ (G.s i) = i from G.s.symm_apply_apply i]

theorem gFlip_inj : Function.Injective G.gFlip := by
  rintro (x | ⟨i, _ | _⟩) (y | ⟨j, _ | _⟩) h <;> simp only [gFlip, Sum.inl.injEq, Sum.inr.injEq,
    Prod.mk.injEq, reduceCtorEq, and_false, and_true, EmbeddingLike.apply_eq_iff_eq] at h ⊢
  all_goals exact h

theorem gNext_inj [Finite I] : Function.Injective G.gNext := by
  have key : ∀ y : G.Y, (∃ i, y = .inl (G.base i)) ∨ (∃ x, (∀ i, G.base i ≠ x) ∧ y = .inl x) ∨
      (∃ i, y = .inr (i, G.w i)) ∨ ∃ i, y = .inr (i, !G.w i) := by
    rintro (x | ⟨i, c⟩)
    · by_cases h : ∃ i, G.base i = x
      · obtain ⟨i, rfl⟩ := h; exact Or.inl ⟨i, rfl⟩
      · push Not at h; exact Or.inr (Or.inl ⟨x, h, rfl⟩)
    · by_cases h : c = G.w i
      · exact Or.inr (Or.inr (Or.inl ⟨i, by rw [h]⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨i, by
          have : c = !G.w i := by revert h; cases c <;> cases G.w i <;> simp
          rw [this]⟩))
  intro y z h
  rcases key y with ⟨i, rfl⟩ | ⟨x, hx, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
    rcases key z with ⟨j, rfl⟩ | ⟨x', hx', rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
    try simp only [gNext_base, gNext_same, gNext_diff] at h
  · injection h with h; injection h with h; rw [h]
  · rw [G.gNext_out x' hx'] at h; cases h
  · injection h with h; injection h with h1 h2; subst h1; simp at h2
  · cases h
  · rw [G.gNext_out x hx] at h; cases h
  · rw [G.gNext_out x hx, G.gNext_out x' hx'] at h
    rw [G.p.injective (Sum.inl.inj h)]
  · rw [G.gNext_out x hx] at h; cases h
  · rw [G.gNext_out x hx] at h; exact (G.p_out x hx j (Sum.inl.inj h).symm).elim
  · injection h with h; injection h with h1 h2; subst h1; simp at h2
  · rw [G.gNext_out x' hx'] at h; cases h
  · injection h with h; injection h with h1 h2; rw [h1]
  · cases h
  · cases h
  · rw [G.gNext_out x' hx'] at h; exact (G.p_out x' hx' i (Sum.inl.inj h)).elim
  · cases h
  · rw [G.inj (Sum.inl.inj h)]

section
variable [Finite R] [Finite I]
instance : Finite G.Y := inferInstanceAs (Finite (R ⊕ (I × Bool)))

def flipP : Perm G.Y := Equiv.ofBijective G.gFlip (Finite.injective_iff_bijective.mp G.gFlip_inj)
def nextP : Perm G.Y := Equiv.ofBijective G.gNext (Finite.injective_iff_bijective.mp G.gNext_inj)

end

/-- Vertex rotation from edge flip and face rotation. -/
def rot {α : Type} (a p : Perm α) : Perm α := a * p⁻¹

theorem rot_inv_iff {α γ : Type} (a p : Perm α) (v : α → γ) :
    (∀ x, v (rot a p x) = v x) ↔ ∀ x, v (a x) = v (p x) := by
  constructor
  · intro h x
    have := h (p x)
    simpa only [rot, Perm.mul_apply, show p⁻¹ (p x) = x from p.symm_apply_apply x] using this
  · intro h x
    have := h (p⁻¹ x)
    rwa [show p (p⁻¹ x) = x from p.apply_symm_apply x] at this

theorem rot_class {α : Type} [Finite α] (a p : Perm α) (x : α) :
    P73.cycleClass (rot a p) (a x) = P73.cycleClass (rot a p) (p x) :=
  (rot_inv_iff a p _).mp (P73.cycleClass_step (rot a p)) x

theorem conn_of_base [Finite I] (hI : Nonempty I)
    (h : ∀ Q : R → Prop, Inv2 G.a G.p Q → (∀ i, Q (G.base i)) → ∀ x, Q x) :
    Conn G.gFlip G.gNext := by
  obtain ⟨i₀⟩ := hI
  intro y z P hP
  let Q : G.Y → Prop := fun y => (P y ↔ P (.inr (i₀, true)))
  have hQ1 : ∀ y, Q (G.gFlip y) ↔ Q y := fun y => iff_congr (hP y).1 Iff.rfl
  have hQ2 : ∀ y, Q (G.gNext y) ↔ Q y := fun y => iff_congr (hP y).2 Iff.rfl
  have hc : ∀ i, Q (.inr (i, true)) ↔ Q (.inr (i, false)) := by
    intro i
    have h1 := hQ2 (.inr (i, G.w i))
    rw [G.gNext_same] at h1
    cases hw : G.w i <;> rw [hw] at h1
    · exact h1
    · exact h1.symm
  have hr : ∀ i, Q (.inr (i, true)) := by
    refine fun i => G.ind_fwd (Q := fun i => Q (.inr (i, true))) ?_ (j := i₀) Iff.rfl i
    intro i hi
    exact (hc _).mpr ((hQ1 (.inr (i, true))).mpr hi)
  have hr' : ∀ i c, Q (.inr (i, c)) := by
    rintro i (_ | _)
    · exact (hc i).mp (hr i)
    · exact hr i
  have hb : ∀ i, Q (.inl (G.base i)) := by
    intro i
    have := (hQ2 (.inr (i, !G.w i))).mpr (hr' _ _)
    rwa [G.gNext_diff] at this
  have hall : ∀ x, Q (.inl x) := by
    refine h (fun x => Q (.inl x)) (fun x => ⟨hQ1 (.inl x), ?_⟩) hb
    by_cases hx : ∃ i, G.base i = x
    · obtain ⟨i, rfl⟩ := hx
      obtain ⟨j, -, hj⟩ := G.p_base i
      exact ⟨fun _ => hb i, fun _ => by rw [hj]; exact hb j⟩
    · have := hQ2 (.inl x)
      rwa [G.gNext_out x (fun i hi => hx ⟨i, hi⟩)] at this
  have hq : ∀ y, Q y := by
    rintro (x | ⟨i, c⟩)
    · exact hall x
    · exact hr' i c
  exact (hq y).trans (hq z).symm

theorem base_of_conn (hI : Nonempty I) (h : Conn G.gFlip G.gNext)
    (Q : R → Prop) (hQ : Inv2 G.a G.p Q) (hb : ∀ i, Q (G.base i)) (x : R) : Q x := by
  obtain ⟨i₀⟩ := hI
  refine (h (.inr (i₀, true)) (.inl x) (Sum.elim Q (fun _ => True)) ?_).mp trivial
  rintro (x | ⟨i, c⟩)
  · refine ⟨(hQ x).1, ?_⟩
    by_cases hx : ∃ i, G.base i = x
    · obtain ⟨i, rfl⟩ := hx
      rw [G.gNext_base]
      exact ⟨fun _ => hb i, fun _ => trivial⟩
    · rw [G.gNext_out x (fun i hi => hx ⟨i, hi⟩)]
      exact (hQ x).2
  · constructor
    · cases c <;> exact Iff.rfl
    · by_cases hc : c = G.w i
      · subst hc; rw [G.gNext_same]; exact Iff.rfl
      · have : c = !G.w i := by revert hc; cases c <;> cases G.w i <;> simp
        subst this
        rw [G.gNext_diff]
        exact ⟨fun _ => trivial, fun _ => hb i⟩

end RingData
#print axioms RingData.conn_of_base
#print axioms RingData.base_of_conn
end CriticalFK.P84
