import CriticalFK.P73SubmapNormalization
import CriticalFK.P72Quot

noncomputable section
open scoped Classical
namespace CriticalFK.P73
open Equiv

variable {α β : Type} [Finite α] [Finite β]

def sumCycleQuotEquiv (f : Perm α) (g : Perm β) :
    Quot (fun x y => sumCongr f g x = y) ≃
      Quot (fun x y => f x = y) ⊕ Quot (fun x y => g x = y) where
  toFun := Quot.lift (Sum.map (Quot.mk _) (Quot.mk _)) (by
    rintro (a | b) y rfl
    · exact congrArg Sum.inl (Quot.sound rfl)
    · exact congrArg Sum.inr (Quot.sound rfl))
  invFun := Sum.elim
    (Quot.lift (fun a => Quot.mk _ (.inl a)) (fun a b h => Quot.sound (congrArg Sum.inl h)))
    (Quot.lift (fun a => Quot.mk _ (.inr a)) (fun a b h => Quot.sound (congrArg Sum.inr h)))
  left_inv := by
    intro q
    induction q using Quot.ind with
    | mk x => cases x <;> rfl
  right_inv := by
    rintro (q | q) <;> induction q using Quot.ind <;> rfl

def sumCycleEquiv (f : Perm α) (g : Perm β) :
    CycleClass (sumCongr f g) ≃ CycleClass f ⊕ CycleClass g :=
  (P72.compEquiv _).trans ((sumCycleQuotEquiv f g).trans
    (sumCongr (P72.compEquiv _).symm (P72.compEquiv _).symm))

theorem cycleCount_sum (f : Perm α) (g : Perm β) :
    cycleCount (sumCongr f g) = cycleCount f + cycleCount g := by
  rw [cycleCount, Nat.card_congr (sumCycleEquiv f g), Nat.card_sum]
  rfl

/-- Insert a marked occurrence after `a` in a permutation cycle. -/
def pointInsert (f : Perm α) (a : α) : Perm (α ⊕ Unit) :=
  sumCongr f (Equiv.refl Unit) * swap (.inl a) (.inr ())

theorem pointInsert_at (f : Perm α) (a : α) : pointInsert f a (.inl a) = .inr () := by
  simp [pointInsert]

theorem pointInsert_new (f : Perm α) (a : α) : pointInsert f a (.inr ()) = .inl (f a) := by
  simp [pointInsert]

theorem pointInsert_other (f : Perm α) (a x : α) (h : x ≠ a) :
    pointInsert f a (.inl x) = .inl (f x) := by
  simp [pointInsert, swap_apply_of_ne_of_ne, h]

def pointRetr (a : α) : α ⊕ Unit → α := Sum.elim id (fun _ => a)

def pointInsertQuotEquiv (f : Perm α) (a : α) :
    Quot (fun x y => pointInsert f a x = y) ≃ Quot (fun x y => f x = y) :=
  P72.quotEquiv (pointRetr a) Sum.inl (by
    rintro (x | ⟨⟩) y rfl
    · by_cases h : x = a
      · subst x
        rw [pointInsert_at]
        rfl
      · rw [pointInsert_other f a x h]
        exact Quot.sound rfl
    · rw [pointInsert_new]
      exact Quot.sound rfl) (by
    rintro x y rfl
    by_cases h : x = a
    · subst x
      have h₁ : Quot.mk (fun x y => pointInsert f a x = y) (.inl a) =
          Quot.mk _ (.inr ()) := Quot.sound (pointInsert_at f a)
      have h₂ : Quot.mk (fun x y => pointInsert f a x = y) (.inr ()) =
          Quot.mk _ (.inl (f a)) := Quot.sound (pointInsert_new f a)
      exact h₁.trans h₂
    · exact Quot.sound (pointInsert_other f a x h)) (by
    rintro (x | ⟨⟩)
    · rfl
    · exact Quot.sound (pointInsert_at f a)) (fun _ => rfl)

def pointInsertCycleEquiv (f : Perm α) (a : α) :
    CycleClass (pointInsert f a) ≃ CycleClass f :=
  (P72.compEquiv _).trans ((pointInsertQuotEquiv f a).trans (P72.compEquiv _).symm)

theorem cycleCount_pointInsert (f : Perm α) (a : α) :
    cycleCount (pointInsert f a) = cycleCount f :=
  Nat.card_congr (pointInsertCycleEquiv f a)

theorem pointInsert_sameCycle (f : Perm α) (a : α) (x y : α ⊕ Unit) :
    (pointInsert f a).SameCycle x y ↔ f.SameCycle (pointRetr a x) (pointRetr a y) := by
  rw [← permGraph_reachable_iff, ← permGraph_reachable_iff]
  unfold permGraph
  rw [P72.reachable_iff_quot, P72.reachable_iff_quot]
  exact (pointInsertQuotEquiv f a).injective.eq_iff.symm

def pointPrepend (f : Perm α) (a : α) : Perm (α ⊕ Unit) :=
  swap (.inl a) (.inr ()) * sumCongr f (Equiv.refl Unit)

theorem pointPrepend_eq (f : Perm α) (a : α) :
    pointPrepend f a = pointInsert f (f.symm a) := by
  apply Equiv.ext
  rintro (x | ⟨⟩)
  · by_cases h : x = f.symm a
    · subst x
      rw [pointInsert_at]
      simp [pointPrepend]
    · rw [pointInsert_other f (f.symm a) x h]
      have hn : f x ≠ a := fun he => h ((f.apply_eq_iff_eq_symm_apply).mp he)
      simp [pointPrepend, swap_apply_of_ne_of_ne, hn]
  · rw [pointInsert_new]
    simp [pointPrepend]

theorem cycleCount_pointPrepend (f : Perm α) (a : α) :
    cycleCount (pointPrepend f a) = cycleCount f := by
  rw [pointPrepend_eq, cycleCount_pointInsert]

theorem pointInsert_inv_mul (f g : Perm α) (a : α) :
    (pointInsert f a)⁻¹ * sumCongr g (Equiv.refl Unit) = pointPrepend (f⁻¹ * g) a := by
  unfold pointInsert pointPrepend
  rw [mul_inv_rev, swap_inv, mul_assoc]
  congr 1
  apply Equiv.ext
  rintro (x | u) <;> rfl

theorem cycleCount_mul_comm (f g : Perm α) : cycleCount (f * g) = cycleCount (g * f) := by
  apply cycleCount_equiv (f * g) (g * f) g
  intro x
  rfl

theorem sum_not_sameCycle (f : Perm α) (g : Perm β) (a : α) (b : β) :
    ¬ Perm.SameCycle (sumCongr f g) (.inl a) (.inr b) := by
  intro h
  have he := cycle_invariant (sumCongr f g) (Sum.elim (fun _ => true) (fun _ => false))
    (by rintro (x | y) <;> rfl) h
  exact Bool.noConfusion he

theorem cycleCount_one : cycleCount (1 : Perm α) = Nat.card α := by
  apply Nat.card_congr
  exact componentLabelEquiv (permGraph (1 : Perm α)) id Function.surjective_id
    (fun a b => by rw [permGraph_reachable_iff, Perm.sameCycle_one]; rfl)

#print axioms cycleCount_sum
#print axioms pointInsert_sameCycle
#print axioms cycleCount_pointPrepend
end CriticalFK.P73
