import CriticalFK.P73CycleCut

noncomputable section
open scoped Classical
namespace CriticalFK.P73
open Equiv

variable {α : Type} [Finite α]

abbrev CycleClass (f : Perm α) := (permGraph f).ConnectedComponent

def cycleClass (f : Perm α) (a : α) : CycleClass f :=
  (permGraph f).connectedComponentMk a

theorem cycleClass_eq_iff (f : Perm α) (a b : α) :
    cycleClass f a = cycleClass f b ↔ f.SameCycle a b :=
  SimpleGraph.ConnectedComponent.eq.trans (permGraph_reachable_iff f a b)

theorem cycleClass_step (f : Perm α) (a : α) : cycleClass f (f a) = cycleClass f a :=
  (cycleClass_eq_iff f _ _).mpr (Perm.SameCycle.apply_left .rfl)

theorem cycle_invariant {β : Type*} (f : Perm α) (v : α → β)
    (hv : ∀ a, v (f a) = v a) {a b : α} (h : f.SameCycle a b) : v a = v b := by
  obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
  have he : ∀ n, v (f^[n] a) = v a := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', hv, ih]
  simpa only [← hn, Perm.coe_pow] using (he n).symm

theorem cycle_transfer (f g : Perm α) (h : ∀ a, g.SameCycle a (f a))
    {a b : α} (hab : f.SameCycle a b) : g.SameCycle a b := by
  apply (cycleClass_eq_iff g _ _).mp
  apply cycle_invariant f (cycleClass g) _ hab
  intro a
  exact (cycleClass_eq_iff g _ _).mpr (h a).symm

theorem cycle_le_swapped (f : Perm α) (a b : α)
    (h : (swap a b * f).SameCycle a b) {x y : α} (hxy : f.SameCycle x y) :
    (swap a b * f).SameCycle x y := by
  apply cycle_transfer f (swap a b * f) _ hxy
  intro x
  have hs : (swap a b * f).SameCycle x ((swap a b * f) x) :=
    Perm.SameCycle.apply_right .rfl
  by_cases ha : f x = a
  · simp only [Perm.mul_apply, ha, swap_apply_left] at hs
    exact ha ▸ hs.trans h.symm
  by_cases hb : f x = b
  · simp only [Perm.mul_apply, hb, swap_apply_right] at hs
    exact hb ▸ hs.trans h
  simpa only [Perm.mul_apply, swap_apply_of_ne_of_ne ha hb] using hs

def mergeClass (f : Perm α) (a b x : α) : CycleClass f :=
  if cycleClass f x = cycleClass f b then cycleClass f a else cycleClass f x

theorem mergeClass_swap (f : Perm α) (a b x : α) :
    mergeClass f a b (swap a b x) = mergeClass f a b x := by
  by_cases ha : x = a
  · subst x
    simp [mergeClass]
  by_cases hb : x = b
  · subst x
    simp [mergeClass]
  rw [swap_apply_of_ne_of_ne ha hb]

theorem mergeClass_step (f : Perm α) (a b x : α) :
    mergeClass f a b ((swap a b * f) x) = mergeClass f a b x := by
  rw [Perm.mul_apply, mergeClass_swap]
  simp only [mergeClass, cycleClass_step]

theorem mergeClass_eq_iff (f : Perm α) (a b x y : α)
    (hab : ¬ f.SameCycle a b) :
    mergeClass f a b x = mergeClass f a b y ↔ (swap a b * f).SameCycle x y := by
  have hs := swap_joins_cycle f hab
  constructor
  · intro h
    have hc : ∀ {x y}, f.SameCycle x y → (swap a b * f).SameCycle x y :=
      fun h => cycle_le_swapped f a b hs h
    unfold mergeClass at h
    split_ifs at h with hx hy hy
    · exact hc ((cycleClass_eq_iff f _ _).mp (hx.trans hy.symm))
    · exact (hc ((cycleClass_eq_iff f _ _).mp hx)).trans
        (hs.symm.trans (hc ((cycleClass_eq_iff f _ _).mp h)))
    · exact (hc ((cycleClass_eq_iff f _ _).mp h)).trans
        (hs.trans (hc ((cycleClass_eq_iff f _ _).mp hy.symm)))
    · exact hc ((cycleClass_eq_iff f _ _).mp h)
  · exact cycle_invariant _ _ (mergeClass_step f a b)

def mergedCycleEquiv (f : Perm α) (a b : α) (hab : ¬ f.SameCycle a b) :
    CycleClass (swap a b * f) ≃ {c : CycleClass f // c ≠ cycleClass f b} := by
  have hne : cycleClass f a ≠ cycleClass f b :=
    fun h => hab ((cycleClass_eq_iff f a b).mp h)
  let v : α → {c : CycleClass f // c ≠ cycleClass f b} := fun x =>
    ⟨mergeClass f a b x, by unfold mergeClass; split_ifs <;> assumption⟩
  let q : CycleClass (swap a b * f) → {c : CycleClass f // c ≠ cycleClass f b} :=
    Quot.lift v (fun x y h => Subtype.ext ((mergeClass_eq_iff f a b x y hab).mpr
      ((permGraph_reachable_iff _ _ _).mp h)))
  apply Equiv.ofBijective q
  constructor
  · intro x y
    refine x.ind ?_
    intro u
    refine y.ind ?_
    intro v h
    apply SimpleGraph.ConnectedComponent.eq.mpr
    apply (permGraph_reachable_iff _ _ _).mpr
    exact (mergeClass_eq_iff f a b u v hab).mp (congrArg Subtype.val h)
  · rintro ⟨c, hc⟩
    obtain ⟨x, rfl⟩ := Quot.exists_rep c
    refine ⟨cycleClass (swap a b * f) x, Subtype.ext ?_⟩
    change cycleClass f x ≠ cycleClass f b at hc
    change mergeClass f a b x = cycleClass f x
    simp [mergeClass, hc]

def cycleCount (f : Perm α) : ℕ := Nat.card (CycleClass f)

theorem cycleCount_swap_join (f : Perm α) (a b : α) (hab : ¬ f.SameCycle a b) :
    cycleCount (swap a b * f) + 1 = cycleCount f := by
  letI := Fintype.ofFinite (CycleClass f)
  have hc := Nat.card_congr (mergedCycleEquiv f a b hab)
  have hp : 0 < Fintype.card (CycleClass f) := Fintype.card_pos_iff.mpr ⟨cycleClass f a⟩
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
    Fintype.card_subtype_eq] at hc
  unfold cycleCount
  rw [hc, Nat.card_eq_fintype_card]
  omega

theorem cycleCount_swap_split (f : Perm α) (a b : α) (hne : a ≠ b)
    (hab : f.SameCycle a b) :
    cycleCount (swap a b * f) = cycleCount f + 1 := by
  have h := cycleCount_swap_join (swap a b * f) a b (swap_splits_cycle f hne hab)
  simpa only [← mul_assoc, swap_mul_self, one_mul] using h.symm

#print axioms cycleCount_swap_join
#print axioms cycleCount_swap_split
end CriticalFK.P73
