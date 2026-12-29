import CriticalFK.P70SphereCrossings

noncomputable section
open scoped Classical
namespace CriticalFK.P70
open ST1 S03

def pairSetoid {α : Type} (f : α → α) (hi : Function.Involutive f) : Setoid α where
  r a b := b = a ∨ b = f a
  iseqv := ⟨fun _ => Or.inl rfl, by
    intro a b h
    rcases h with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (hi a).symm, by
    intro a b c hab hbc
    rcases hab with rfl | rfl <;> rcases hbc with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inr rfl
    · exact Or.inl (hi a)⟩

abbrev PairOrbit {α : Type} (f : α → α) (hi : Function.Involutive f) := Quotient (pairSetoid f hi)

def pairOf {α : Type} (f : α → α) (hi : Function.Involutive f) (a : α) : PairOrbit f hi :=
  Quotient.mk _ a

theorem pairOf_flip {α : Type} (f : α → α) (hi : Function.Involutive f) (a : α) :
    pairOf f hi (f a) = pairOf f hi a := by
  exact Quotient.sound (Or.inr (hi a).symm)

def pairRepresentative {α : Type} (f : α → α) (hi : Function.Involutive f)
    (a₀ : α) (q : PairOrbit f hi) : α := if q = pairOf f hi a₀ then a₀ else q.out

theorem pairRepresentative_spec {α : Type} (f : α → α) (hi : Function.Involutive f)
    (a₀ : α) (q : PairOrbit f hi) : pairOf f hi (pairRepresentative f hi a₀ q) = q := by
  unfold pairRepresentative
  split
  · exact ‹q = pairOf f hi a₀›.symm
  · exact Quotient.out_eq q

def pairProductEquiv {α : Type} (f : α → α) (hi : Function.Involutive f)
    (hne : ∀ a, f a ≠ a) (a₀ : α) : PairOrbit f hi × Bool ≃ α where
  toFun x := if x.2 then f (pairRepresentative f hi a₀ x.1) else pairRepresentative f hi a₀ x.1
  invFun a := (pairOf f hi a, decide (a ≠ pairRepresentative f hi a₀ (pairOf f hi a)))
  left_inv x := by
    rcases x with ⟨q, b⟩
    cases b <;> dsimp only <;>
      simp only [Bool.false_eq_true, ↓reduceIte, pairOf_flip, pairRepresentative_spec]
    · simp
    · simp [hne]
  right_inv a := by
    dsimp only
    have h : a = pairRepresentative f hi a₀ (pairOf f hi a) ∨
        a = f (pairRepresentative f hi a₀ (pairOf f hi a)) :=
      Quotient.exact (pairRepresentative_spec f hi a₀ (pairOf f hi a))
    rcases h with h | h
    · have hn : ¬ a ≠ pairRepresentative f hi a₀ (pairOf f hi a) := fun hne => hne h
      simp only [hn, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact h.symm
    · have hn : a ≠ pairRepresentative f hi a₀ (pairOf f hi a) := by
        intro he
        exact hne _ (h.symm.trans he)
      simp only [decide_eq_true_eq]
      split_ifs with hh
      · exact h.symm

theorem pairProductEquiv_flip {α : Type} (f : α → α) (hi : Function.Involutive f)
    (hne : ∀ a, f a ≠ a) (a₀ : α) (x : PairOrbit f hi × Bool) :
    pairProductEquiv f hi hne a₀ (x.1, !x.2) = f (pairProductEquiv f hi hne a₀ x) := by
  cases hb : x.2 <;> simp [pairProductEquiv, hb, hi _]

theorem pairOrbit_card {α : Type} [Fintype α] (f : α → α) (hi : Function.Involutive f)
    (hne : ∀ a, f a ≠ a) (a₀ : α) (n : ℕ+) (hc : Fintype.card α = 2 * (n : ℕ)) :
    Nat.card (PairOrbit f hi) = (n : ℕ) := by
  have h := Nat.card_congr (pairProductEquiv f hi hne a₀)
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool,
    Nat.card_eq_fintype_card (α := α), hc] at h
  omega

def involutionDartEquiv {α : Type} [Fintype α] (f : α → α) (hi : Function.Involutive f)
    (hne : ∀ a, f a ≠ a) (a₀ : α) (n : ℕ+) (hc : Fintype.card α = 2 * (n : ℕ)) : Dart n ≃ α :=
  letI : Fintype (PairOrbit f hi) := Fintype.ofFinite _
  let e := Fintype.equivOfCardEq (α := Fin (n : ℕ)) (β := PairOrbit f hi)
    (by rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, pairOrbit_card f hi hne a₀ n hc])
  let e' := e.trans (Equiv.swap (e ⟨0, n.property⟩) (pairOf f hi a₀))
  (Equiv.prodCongr e' (Equiv.refl Bool)).trans (pairProductEquiv f hi hne a₀)

theorem involutionDartEquiv_flip {α : Type} [Fintype α] (f : α → α) (hi : Function.Involutive f)
    (hne : ∀ a, f a ≠ a) (a₀ : α) (n : ℕ+) (hc : Fintype.card α = 2 * (n : ℕ)) (a : Dart n) :
    involutionDartEquiv f hi hne a₀ n hc (edgeFlip n a) = f (involutionDartEquiv f hi hne a₀ n hc a) := by
  rw [edgeFlip_apply]
  dsimp only [involutionDartEquiv, Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.refl_apply]
  simpa only [Equiv.prodCongr_apply, Equiv.refl_apply, Prod.map, Prod.fst, Prod.snd] using
    pairProductEquiv_flip f hi hne a₀
      ((Equiv.prodCongr _ (Equiv.refl Bool)) a)

theorem involutionDartEquiv_root {α : Type} [Fintype α] (f : α → α) (hi : Function.Involutive f)
    (hne : ∀ a, f a ≠ a) (a₀ : α) (n : ℕ+) (hc : Fintype.card α = 2 * (n : ℕ)) :
    involutionDartEquiv f hi hne a₀ n hc (root n) = a₀ := by
  simp [involutionDartEquiv, root, pairProductEquiv, pairRepresentative]

#print axioms involutionDartEquiv
#print axioms involutionDartEquiv_flip
#print axioms involutionDartEquiv_root
end CriticalFK.P70
