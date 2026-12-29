import CriticalFK.P84Direct

/-! The marked glued map determines both perimeters. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P84
open Equiv ST1 S03 RingData

theorem ring_step {R R' I I' : Type} (G : RingData R I) (G' : RingData R' I')
    (cr : G.Y → Prop) (cr' : G'.Y → Prop)
    (h1 : ∀ i b, cr (.inr (i, b))) (h2 : ∀ i, ¬ cr (.inl (G.base i)))
    (h1' : ∀ i b, cr' (.inr (i, b))) (h2' : ∀ i, ¬ cr' (.inl (G'.base i)))
    (h : G.Y ≃ G'.Y) (hh : Iso G.gFlip G.gNext cr G'.gFlip G'.gNext cr' h)
    {i : I} {i' : I'} (hi : h (.inr (i, true)) = .inr (i', true)) :
    G.w (G.s i) = G'.w (G'.s i') ∧ h (.inr (G.s i, true)) = .inr (G'.s i', true) := by
  have e1 : h (.inr (G.s i, false)) = .inr (G'.s i', false) := by
    have := hh.flip (.inr (i, true))
    rw [hi] at this
    exact this
  generalize G.s i = j at e1 ⊢
  generalize G'.s i' = j' at e1 ⊢
  have e2 := hh.face (.inr (j, false))
  rw [e1] at e2
  have e3 := hh.cross (G.gNext (.inr (j, false)))
  rw [e2] at e3
  cases hw : G.w j <;> cases hw' : G'.w j'
  · have k1 := G.gNext_same j
    have k2 := G'.gNext_same j'
    rw [hw] at k1; rw [hw'] at k2
    rw [k1, k2] at e2
    exact ⟨rfl, e2⟩
  · have k1 := G.gNext_same j
    have k2 := G'.gNext_diff j'
    rw [hw] at k1; rw [hw'] at k2
    change G'.gNext (.inr (j', false)) = _ at k2
    rw [k1, k2] at e3
    exact (h2' j' (e3.mp (h1 _ _))).elim
  · have k1 := G.gNext_diff j
    have k2 := G'.gNext_same j'
    rw [hw] at k1; rw [hw'] at k2
    change G.gNext (.inr (j, false)) = _ at k1
    rw [k1, k2] at e3
    exact (h2 j (e3.mpr (h1' _ _))).elim
  · have k1 := G.gNext_diff j
    have k2 := G'.gNext_diff j'
    rw [hw] at k1; rw [hw'] at k2
    change G.gNext (.inr (j, false)) = _ at k1
    change G'.gNext (.inr (j', false)) = _ at k2
    rw [k1, k2] at e2
    have e4 := hh.face (.inl (G.base j))
    rw [e2, G.gNext_base, G'.gNext_base, hw, hw'] at e4
    exact ⟨rfl, e4⟩

theorem crossed_base {k l : ℕ} {w : RingWord k l} {D : Disk k} {E : Disk l}
    {G : RingData (DiskDart D ⊕ DiskDart E) (Fin (k+l))}
    (hb : ∀ i, ringBase w D E i = some (.inl (G.base i))) (i : Fin (k+l)) :
    ¬ ringCrossed D E (.inl (G.base i)) := base_uncrossed (hb i)

/-- Equal marked carriers have equal perimeters. -/
theorem cut_types {Y : Type} {al ph : Y → Y} {cr : Y → Prop} {y₀ : Y} {k l k' l' : ℕ}
    {w : RingWord k l} {w' : RingWord k' l'} {D : Disk k} {D' : Disk k'} {E : Disk l} {E' : Disk l'}
    (h : Cut al ph cr y₀ w D E) (h' : Cut al ph cr y₀ w' D' E') : k = k' ∧ l = l' := by
  obtain ⟨g, hg, i₀, hi, h0⟩ := h
  obtain ⟨g', hg', i₀', hi', h0'⟩ := h'
  have hkl : 0 < k + l := by have := i₀.isLt; omega
  have hkl' : 0 < k' + l' := by have := i₀'.isLt; omega
  obtain ⟨G, ha, hp, hw, hs, hb, hf, hn⟩ := glue_exists hkl w D E
  obtain ⟨G', ha', hp', hw', hs', hb', hf', hn'⟩ := glue_exists hkl' w' D' E'
  have hiso := hg.symm.trans hg'
  have hiso' : Iso G.gFlip G.gNext (ringCrossed D E) G'.gFlip G'.gNext (ringCrossed D' E')
      (g.symm.trans g') := by
    refine ⟨fun x => ?_, fun x => ?_, hiso.cross⟩
    · rw [hf, hf']; exact hiso.flip x
    · rw [hn, hn']; exact hiso.face x
  have hstart : (g.symm.trans g') (.inr (i₀, true)) = .inr (i₀', true) := by
    change g' (g.symm _) = _
    rw [← h0, Equiv.symm_apply_apply, h0']
  have hall : ∀ m : ℕ, (g.symm.trans g') (.inr ((cycP (k+l) ^ m) i₀, true)) =
      .inr ((cycP (k'+l') ^ m) i₀', true) := by
    intro m
    induction m with
    | zero => exact hstart
    | succ m ih =>
      have := (ring_step G G' (ringCrossed D E) (ringCrossed D' E') (fun _ _ => trivial)
        (crossed_base hb) (fun _ _ => trivial) (crossed_base hb') _ hiso' ih).2
      rw [hs, hs'] at this
      rw [pow_succ', pow_succ']
      exact this
  have hword : ∀ m : ℕ, w.val ((cycP (k+l) ^ (m+1)) i₀) = w'.val ((cycP (k'+l') ^ (m+1)) i₀') := by
    intro m
    have := (ring_step G G' (ringCrossed D E) (ringCrossed D' E') (fun _ _ => trivial)
        (crossed_base hb) (fun _ _ => trivial) (crossed_base hb') _ hiso' (hall m)).1
    rw [hs, hs', hw, hw'] at this
    rw [pow_succ', pow_succ']
    exact this
  have hv : ∀ m, ((cycP (k+l) ^ m) i₀).val = m % (k+l) := by
    intro m; rw [cycP_iter, hi, Nat.zero_add]
  have hv' : ∀ m, ((cycP (k'+l') ^ m) i₀').val = m % (k'+l') := by
    intro m; rw [cycP_iter, hi', Nat.zero_add]
  have hiff : ∀ m, m % (k+l) = 0 ↔ m % (k'+l') = 0 := by
    intro m
    have e1 : m % (k+l) = 0 ↔ (cycP (k+l) ^ m) i₀ = i₀ := by rw [Fin.ext_iff, hv, hi]
    have e2 : m % (k'+l') = 0 ↔ (cycP (k'+l') ^ m) i₀' = i₀' := by rw [Fin.ext_iff, hv', hi']
    rw [e1, e2]
    constructor
    · intro h
      have := hall m
      rw [h, hstart] at this
      exact (Prod.ext_iff.mp (Sum.inr.inj this)).1.symm
    · intro h
      have := hall m
      rw [h, ← hstart] at this
      exact (Prod.ext_iff.mp (Sum.inr.inj ((g.symm.trans g').injective this))).1
  have hN : k + l = k' + l' := by
    refine Nat.dvd_antisymm (Nat.dvd_of_mod_eq_zero ((hiff _).mpr (Nat.mod_self _)))
      (Nat.dvd_of_mod_eq_zero ((hiff _).mp (Nat.mod_self _)))
  have hk : k = k' := by
    rw [← w.property, ← w'.property]
    refine Finset.card_bij (fun i _ => Fin.cast hN i) ?_ ?_ ?_
    · intro i hi1
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi1 ⊢
      refine Eq.trans ?_ hi1
      have := hword (i.val + (k+l) - 1)
      have e1 : i.val + (k+l) - 1 + 1 = i.val + (k+l) := by omega
      rw [e1] at this
      have e2 : (cycP (k+l) ^ (i.val + (k+l))) i₀ = i := by
        apply Fin.ext; rw [hv, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
      have e3 : (cycP (k'+l') ^ (i.val + (k+l))) i₀' = Fin.cast hN i := by
        apply Fin.ext
        have hi1 := i.isLt
        rw [hv', show i.val + (k+l) = i.val + (k'+l') by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
        rfl
      rw [e2, e3] at this
      exact this.symm
    · intro i _ j _ h; exact Fin.cast_injective hN h
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      refine ⟨Fin.cast hN.symm j, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine Eq.trans ?_ hj
      have := hword (j.val + (k+l) - 1)
      have e1 : j.val + (k+l) - 1 + 1 = j.val + (k+l) := by omega
      rw [e1] at this
      have e2 : (cycP (k+l) ^ (j.val + (k+l))) i₀ = Fin.cast hN.symm j := by
        apply Fin.ext
        have hj1 := j.isLt
        rw [hv, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rfl
      have e3 : (cycP (k'+l') ^ (j.val + (k+l))) i₀' = j := by
        apply Fin.ext
        rw [hv', show j.val + (k+l) = j.val + (k'+l') by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt j.isLt]
      rw [e2, e3] at this
      exact this
  exact ⟨hk, by omega⟩

#print axioms cut_types
end CriticalFK.P84
