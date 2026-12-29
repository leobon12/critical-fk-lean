import CriticalFK.P73FaceCycles

/-! Switching two incoming arrows splits one cycle or joins two cycles. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P73
open Equiv Function

variable {α : Type} [Finite α]

theorem iterate_ne_at_period (f : Perm α) (a : α) {i j : ℕ}
    (hi : i < minimalPeriod f a) (hj : j < minimalPeriod f a) (hne : i ≠ j) :
    f^[i] a ≠ f^[j] a := fun h =>
  hne (iterate_injOn_Iio_minimalPeriod hi hj h)

theorem swap_iterate_initial (f : Perm α) (a b : α) {n : ℕ}
    (hn : n < minimalPeriod f a) (hb : f^[n] a = b) :
    ∀ k < n, (Equiv.swap a b * f)^[k] a = f^[k] a := by
  intro k hk
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iterate_succ_apply', ih (by omega), Perm.mul_apply, ← iterate_succ_apply' (f := (f : α → α))]
    apply swap_apply_of_ne_of_ne
    · exact iterate_ne_at_period f a (by omega)
        (lt_of_le_of_lt (Nat.zero_le _) hn) (by omega)
    · rw [← hb]
      exact iterate_ne_at_period f a (by omega) hn (by omega)

theorem swap_splits_cycle (f : Perm α) {a b : α} (hne : a ≠ b)
    (hab : f.SameCycle a b) : ¬ (Equiv.swap a b * f).SameCycle a b := by
  let i := (permOrbitEquiv f a).symm ⟨b, hab⟩
  have hi : f^[i.val] a = b := congrArg Subtype.val ((permOrbitEquiv f a).apply_symm_apply _)
  have hn : 0 < i.val := by
    by_contra hn
    have hz : i.val = 0 := by omega
    exact hne (by simpa [hz] using hi)
  have hp : IsPeriodicPt (Equiv.swap a b * f) i.val a := by
    obtain ⟨n, hn'⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    change (Equiv.swap a b * f)^[i.val] a = a
    rw [hn', iterate_succ_apply', swap_iterate_initial f a b i.isLt hi n (by omega),
      Perm.mul_apply, ← iterate_succ_apply' (f := (f : α → α)), ← hn', hi, swap_apply_right]
  intro h
  obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
  have hk' : (Equiv.swap a b * f)^[k % i.val] a = b := by
    rw [hp.iterate_mod_apply]
    simpa only [Perm.coe_pow] using hk
  rw [swap_iterate_initial f a b i.isLt hi _ (Nat.mod_lt _ hn), ← hi] at hk'
  have he := iterate_injOn_Iio_minimalPeriod
    (lt_trans (Nat.mod_lt _ hn) i.isLt) i.isLt hk'
  exact (Nat.ne_of_lt (Nat.mod_lt _ hn)) he

theorem swap_joins_cycle (f : Perm α) {a b : α} (hab : ¬ f.SameCycle a b) :
    (Equiv.swap a b * f).SameCycle a b := by
  have hn : 0 < minimalPeriod f a :=
    minimalPeriod_pos_of_mem_periodicPts (f.injective.mem_periodicPts a)
  have hinit : ∀ k < minimalPeriod f a, (Equiv.swap a b * f)^[k] a = f^[k] a := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [iterate_succ_apply', ih (by omega), Perm.mul_apply, ← iterate_succ_apply' (f := (f : α → α))]
      apply swap_apply_of_ne_of_ne
      · exact iterate_ne_at_period f a hk hn (by omega)
      · intro hb
        apply hab
        rw [← hb]
        exact (permGraph_reachable_iff f _ _).mp (permGraph_iterate f a _)
  have hstep : (Equiv.swap a b * f)^[minimalPeriod f a] a = b := by
    obtain ⟨n, hn'⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    rw [hn', iterate_succ_apply', hinit _ (by omega), Perm.mul_apply,
      ← iterate_succ_apply' (f := (f : α → α)), ← hn', iterate_minimalPeriod, swap_apply_left]
  have h := (permGraph_reachable_iff _ _ _).mp
    (permGraph_iterate (Equiv.swap a b * f) a (minimalPeriod f a))
  rwa [hstep] at h

theorem swapped_sameCycle_iff (f : Perm α) {a b : α} (hne : a ≠ b) :
    (Equiv.swap a b * f).SameCycle a b ↔ ¬ f.SameCycle a b := by
  exact ⟨fun h hf => swap_splits_cycle f hne hf h, swap_joins_cycle f⟩

#print axioms swap_splits_cycle
#print axioms swapped_sameCycle_iff
end CriticalFK.P73
