import CriticalFK.P73PointInsertion
import CriticalFK.P73CutFaces

noncomputable section
open scoped Classical
namespace CriticalFK.P73
open Equiv

variable {α β : Type} [Finite α] [Finite β]
variable (f : Perm α) (g : Perm β) (a : α) (b : β)

def joinedPerm : Perm (α ⊕ β) :=
  sumCongr f g * @swap (α ⊕ β) (Classical.decEq _) (.inl a) (.inr b)

abbrev JoinedCycleLabel := Option
  ({c : CycleClass f // c ≠ cycleClass f a} ⊕ {c : CycleClass g // c ≠ cycleClass g b})

def joinedCycleLabel : α ⊕ β → JoinedCycleLabel f g a b
  | .inl x => if h : cycleClass f x = cycleClass f a then none else some (.inl ⟨_, h⟩)
  | .inr y => if h : cycleClass g y = cycleClass g b then none else some (.inr ⟨_, h⟩)

theorem joinedCycleLabel_left : joinedCycleLabel f g a b (.inl a) = none := by
  simp [joinedCycleLabel]

theorem joinedCycleLabel_right : joinedCycleLabel f g a b (.inr b) = none := by
  simp [joinedCycleLabel]

theorem joinedCycleLabel_none_left (x : α) :
    joinedCycleLabel f g a b (.inl x) = none ↔ f.SameCycle a x := by
  simp only [joinedCycleLabel]
  split_ifs with h
  · exact iff_of_true rfl ((cycleClass_eq_iff f _ _).mp h).symm
  · exact iff_of_false (by simp) (fun hc => h ((cycleClass_eq_iff f _ _).mpr hc.symm))

theorem joinedCycleLabel_none_right (y : β) :
    joinedCycleLabel f g a b (.inr y) = none ↔ g.SameCycle b y := by
  simp only [joinedCycleLabel]
  split_ifs with h
  · exact iff_of_true rfl ((cycleClass_eq_iff g _ _).mp h).symm
  · exact iff_of_false (by simp) (fun hc => h ((cycleClass_eq_iff g _ _).mpr hc.symm))

theorem joinedCycleLabel_step (x : α ⊕ β) :
    joinedCycleLabel f g a b (joinedPerm f g a b x) = joinedCycleLabel f g a b x := by
  letI : DecidableEq (α ⊕ β) := Classical.decEq _
  have hf (y : α ⊕ β) : joinedCycleLabel f g a b (sumCongr f g y) = joinedCycleLabel f g a b y := by
    cases y <;> simp only [sumCongr_apply, Sum.map_inl, Sum.map_inr,
      joinedCycleLabel, cycleClass_step]
  rw [joinedPerm, Perm.mul_apply, hf]
  by_cases h₁ : x = .inl a
  · subst x
    rw [swap_apply_left, joinedCycleLabel_left, joinedCycleLabel_right]
  by_cases h₂ : x = .inr b
  · subst x
    rw [swap_apply_right, joinedCycleLabel_left, joinedCycleLabel_right]
  rw [swap_apply_of_ne_of_ne h₁ h₂]

theorem joinedCycleLabel_surjective : Function.Surjective (joinedCycleLabel f g a b) := by
  intro z
  cases z with
  | none => exact ⟨.inl a, joinedCycleLabel_left f g a b⟩
  | some z =>
    rcases z with ⟨c, hc⟩ | ⟨c, hc⟩
    · obtain ⟨x, rfl⟩ := Quot.exists_rep c
      change cycleClass f x ≠ cycleClass f a at hc
      exact ⟨.inl x, by simp only [joinedCycleLabel, dif_neg hc]; rfl⟩
    · obtain ⟨y, rfl⟩ := Quot.exists_rep c
      change cycleClass g y ≠ cycleClass g b at hc
      exact ⟨.inr y, by simp only [joinedCycleLabel, dif_neg hc]; rfl⟩

theorem joinedCycleLabel_card :
    Nat.card (JoinedCycleLabel f g a b) + 1 = cycleCount f + cycleCount g := by
  letI := Fintype.ofFinite (CycleClass f)
  letI := Fintype.ofFinite (CycleClass g)
  have hf : 0 < Fintype.card (CycleClass f) :=
    Fintype.card_pos_iff.mpr ⟨cycleClass f a⟩
  have hg : 0 < Fintype.card (CycleClass g) :=
    Fintype.card_pos_iff.mpr ⟨cycleClass g b⟩
  simp only [JoinedCycleLabel, Nat.card_eq_fintype_card, Fintype.card_option,
    Fintype.card_sum, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
    cycleCount, Nat.card_eq_fintype_card]
  omega

theorem joinedPerm_count : cycleCount (joinedPerm f g a b) + 1 = cycleCount f + cycleCount g := by
  rw [joinedPerm, cycleCount_mul_comm]
  have h := cycleCount_swap_join (sumCongr f g) (.inl a) (.inr b) (sum_not_sameCycle f g a b)
  rw [cycleCount_sum] at h
  exact h

theorem joinedPerm_sameCycle (x y : α ⊕ β) :
    (joinedPerm f g a b).SameCycle x y ↔ joinedCycleLabel f g a b x = joinedCycleLabel f g a b y := by
  apply sameCycle_iff_label_of_card _ _ (joinedCycleLabel_step f g a b)
    (joinedCycleLabel_surjective f g a b)
  have h₁ := joinedCycleLabel_card f g a b
  have h₂ := joinedPerm_count f g a b
  omega

theorem joinedPerm_root_left (x : α) :
    (joinedPerm f g a b).SameCycle (.inr b) (.inl x) ↔ f.SameCycle a x := by
  rw [joinedPerm_sameCycle, joinedCycleLabel_right, eq_comm, joinedCycleLabel_none_left]

theorem joinedPerm_root_right (y : β) :
    (joinedPerm f g a b).SameCycle (.inr b) (.inr y) ↔ g.SameCycle b y := by
  rw [joinedPerm_sameCycle, joinedCycleLabel_right, eq_comm, joinedCycleLabel_none_right]

theorem joinedPerm_other_left (x : α) (hx : ¬ f.SameCycle a x) (y : α ⊕ β) :
    (joinedPerm f g a b).SameCycle (.inl x) y ↔ ∃ z, y = .inl z ∧ f.SameCycle x z := by
  rw [joinedPerm_sameCycle]
  have hn : cycleClass f x ≠ cycleClass f a :=
    fun he => hx ((cycleClass_eq_iff f _ _).mp he).symm
  cases y with
  | inl z =>
    simp only [joinedCycleLabel, dif_neg hn, Sum.inl.injEq, exists_eq_left']
    by_cases hz : cycleClass f z = cycleClass f a
    · rw [dif_pos hz]
      exact iff_of_false (by simp) (fun h => hn (((cycleClass_eq_iff f _ _).mpr h).trans hz))
    · rw [dif_neg hz]
      simp only [Option.some.injEq, Sum.inl.injEq, Subtype.mk.injEq, cycleClass_eq_iff]
  | inr z =>
    simp only [joinedCycleLabel, dif_neg hn, Sum.inr_ne_inl, false_and, exists_false]
    split_ifs <;> simp

theorem joinedPerm_other_right (y : β) (hy : ¬ g.SameCycle b y) (x : α ⊕ β) :
    (joinedPerm f g a b).SameCycle (.inr y) x ↔ ∃ z, x = .inr z ∧ g.SameCycle y z := by
  rw [joinedPerm_sameCycle]
  have hn : cycleClass g y ≠ cycleClass g b :=
    fun he => hy ((cycleClass_eq_iff g _ _).mp he).symm
  cases x with
  | inr z =>
    simp only [joinedCycleLabel, dif_neg hn, Sum.inr.injEq, exists_eq_left']
    by_cases hz : cycleClass g z = cycleClass g b
    · rw [dif_pos hz]
      exact iff_of_false (by simp) (fun h => hn (((cycleClass_eq_iff g _ _).mpr h).trans hz))
    · rw [dif_neg hz]
      simp only [Option.some.injEq, Sum.inr.injEq, Subtype.mk.injEq, cycleClass_eq_iff]
  | inl z =>
    simp only [joinedCycleLabel, dif_neg hn, Sum.inl_ne_inr, false_and, exists_false]
    split_ifs <;> simp

#print axioms joinedPerm_sameCycle
#print axioms joinedPerm_other_left
end CriticalFK.P73
