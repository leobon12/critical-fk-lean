import CriticalFK.P73BridgeStatistics

noncomputable section
open scoped Classical
namespace CriticalFK.P73
open Equiv Function ST1 S03

variable {α : Type} [Finite α]

theorem cycleSize_eq_period (f : Perm α) (a : α) :
    cycleSize f a = minimalPeriod f a := by
  rw [cycleSize, ← Nat.card_congr (permOrbitEquiv f a), Nat.card_fin]

theorem cycleSize_sameCycle (f : Perm α) {a b : α} (h : f.SameCycle a b) :
    cycleSize f a = cycleSize f b := by
  apply Nat.card_congr
  exact Equiv.subtypeEquivRight (fun x => ⟨fun ha => h.symm.trans ha, fun hb => h.trans hb⟩)

theorem cycleSize_inv (f : Perm α) (a : α) : cycleSize f⁻¹ a = cycleSize f a :=
  Nat.card_congr (Equiv.subtypeEquivRight (fun _ => Perm.sameCycle_inv))

theorem pointInsert_period_new (f : Perm α) (a : α) :
    minimalPeriod (pointInsert f a) (.inr ()) = minimalPeriod f a + 1 := by
  have he : pointInsert f a = pointPrepend f (f a) := by
    rw [pointPrepend_eq, symm_apply_apply]
  rw [← cycleSize_eq_period, he, cycleSize_pointPrepend_root,
    cycleSize_sameCycle f (Perm.SameCycle.apply_left Perm.SameCycle.rfl), cycleSize_eq_period]

theorem pointInsert_iter_new (f : Perm α) (a : α) (n : ℕ)
    (hn : n < minimalPeriod f a) :
    (pointInsert f a)^[n + 1] (.inr ()) = .inl (f^[n + 1] a) := by
  induction n with
  | zero => exact pointInsert_new f a
  | succ n ih =>
    rw [iterate_succ_apply', ih (by omega), pointInsert_other]
    · simp only [iterate_succ_apply']
    · exact iterate_ne_at_period f a (i := n + 1) (j := 0) (by omega) (by omega) (by omega)

theorem split_cycle_periods (f : Perm α) (a b : α) (m : ℕ)
    (hm : 0 < m) (hlt : m < minimalPeriod f a) (hb : f^[m] a = b) :
    minimalPeriod (swap a b * f) a = m ∧
      minimalPeriod (swap a b * f) b = minimalPeriod f a - m := by
  have hne : a ≠ b := by
    rw [← hb]
    exact iterate_ne_at_period f a (i := 0) (j := m) (by omega) hlt (by omega)
  have hab : f.SameCycle a b := hb ▸ (permGraph_reachable_iff f _ _).mp (permGraph_iterate f a m)
  let g := swap a b * f
  have hsep : ¬ g.SameCycle a b := swap_splits_cycle f hne hab
  have hfg : swap a b * g = f := by simp [g, ← mul_assoc]
  have hsum := P182.join_period g hsep
  rw [hfg] at hsum
  have hturn := P182.join_turn g hsep
  rw [hfg] at hturn
  have hbpos := P182.period_pos g b
  have ha : minimalPeriod g a = m := by
    by_contra hn
    exact iterate_ne_at_period f a (i := minimalPeriod g a) (j := m)
      (by omega) hlt hn (hturn.trans hb.symm)
  change minimalPeriod g a = m ∧ minimalPeriod g b = minimalPeriod f a - m
  exact ⟨ha, by omega⟩

#print axioms split_cycle_periods
end CriticalFK.P73
