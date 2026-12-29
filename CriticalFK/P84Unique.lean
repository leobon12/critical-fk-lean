import CriticalFK.P84Sphere

/-! The word and both rooted disks are determined by the glued map with its
marked ring link. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P84
open Equiv ST1 S03 RingData

/-- An isomorphism of glued maps fixing the starting link fixes the ring and the word. -/
theorem ring_rigid {R R' : Type} {m : ℕ} (G : RingData R (Fin m)) (G' : RingData R' (Fin m))
    (hs : G.s = G'.s) (cr : G.Y → Prop) (cr' : G'.Y → Prop)
    (h1 : ∀ i b, cr (.inr (i, b))) (h2 : ∀ i, ¬ cr (.inl (G.base i)))
    (h1' : ∀ i b, cr' (.inr (i, b))) (h2' : ∀ i, ¬ cr' (.inl (G'.base i)))
    (h : G.Y ≃ G'.Y) (hh : Iso G.gFlip G.gNext cr G'.gFlip G'.gNext cr' h)
    (i₀ : Fin m) (h0 : h (.inr (i₀, true)) = .inr (i₀, true)) :
    G.w = G'.w ∧ (∀ y, h (.inr y) = .inr y) ∧ ∀ i, h (.inl (G.base i)) = .inl (G'.base i) := by
  have hstep : ∀ i, h (.inr (i, true)) = .inr (i, true) →
      h (.inr (G.s i, false)) = .inr (G.s i, false) ∧ G.w (G.s i) = G'.w (G.s i) ∧
        h (.inr (G.s i, true)) = .inr (G.s i, true) := by
    intro i hi
    have e1 : h (.inr (G.s i, false)) = .inr (G.s i, false) := by
      have := hh.flip (.inr (i, true))
      rw [hi] at this
      change h (.inr (G.s i, false)) = .inr (G'.s i, false) at this
      rw [this, hs]
    generalize G.s i = j at e1 ⊢
    have e2 := hh.face (.inr (j, false))
    rw [e1] at e2
    have e3 := hh.cross (G.gNext (.inr (j, false)))
    rw [e2] at e3
    cases hw : G.w j <;> cases hw' : G'.w j
    · have k1 := G.gNext_same j
      have k2 := G'.gNext_same j
      rw [hw] at k1; rw [hw'] at k2
      rw [k1, k2] at e2
      exact ⟨e1, rfl, e2⟩
    · have k1 := G.gNext_same j
      have k2 := G'.gNext_diff j
      rw [hw] at k1; rw [hw'] at k2
      change G'.gNext (.inr (j, false)) = _ at k2
      rw [k1, k2] at e3
      exact (h2' j (e3.mp (h1 _ _))).elim
    · have k1 := G.gNext_diff j
      have k2 := G'.gNext_same j
      rw [hw] at k1; rw [hw'] at k2
      change G.gNext (.inr (j, false)) = _ at k1
      rw [k1, k2] at e3
      exact (h2 j (e3.mpr (h1' _ _))).elim
    · have k1 := G.gNext_diff j
      have k2 := G'.gNext_diff j
      rw [hw] at k1; rw [hw'] at k2
      change G.gNext (.inr (j, false)) = _ at k1
      change G'.gNext (.inr (j, false)) = _ at k2
      rw [k1, k2] at e2
      have e4 := hh.face (.inl (G.base j))
      rw [e2, G.gNext_base, G'.gNext_base, hw, hw'] at e4
      exact ⟨e1, rfl, e4⟩
  have hall : ∀ i, h (.inr (i, true)) = .inr (i, true) :=
    fun i => G.ind_fwd (Q := fun i => h (.inr (i, true)) = .inr (i, true))
      (fun i hi => (hstep i hi).2.2) h0 i
  have hprev : ∀ j, ∃ i, G.s i = j := fun j => G.s.surjective j
  have hw : G.w = G'.w := by
    funext j; obtain ⟨i, rfl⟩ := hprev j; exact (hstep i (hall i)).2.1
  have hy : ∀ y, h (.inr y) = .inr y := by
    rintro ⟨j, _ | _⟩
    · obtain ⟨i, rfl⟩ := hprev j; exact (hstep i (hall i)).1
    · exact hall j
  refine ⟨hw, hy, fun i => ?_⟩
  have e := hh.face (.inr (i, !G.w i))
  rw [hy, G.gNext_diff] at e
  rw [e, hw, G'.gNext_diff]

/-- The induced isomorphism outside the ring. -/
theorem outer_iso {R R' : Type} {m : ℕ} (G : RingData R (Fin m)) (G' : RingData R' (Fin m))
    (hs : G.s = G'.s) (cr : G.Y → Prop) (cr' : G'.Y → Prop)
    (h1 : ∀ i b, cr (.inr (i, b))) (h2 : ∀ i, ¬ cr (.inl (G.base i)))
    (h1' : ∀ i b, cr' (.inr (i, b))) (h2' : ∀ i, ¬ cr' (.inl (G'.base i)))
    (h : G.Y ≃ G'.Y) (hh : Iso G.gFlip G.gNext cr G'.gFlip G'.gNext cr' h)
    (i₀ : Fin m) (h0 : h (.inr (i₀, true)) = .inr (i₀, true)) :
    G.w = G'.w ∧ ∃ f : R ≃ R', (∀ x, f (G.a x) = G'.a (f x)) ∧ (∀ x, f (G.p x) = G'.p (f x)) ∧
      (∀ x, cr (.inl x) ↔ cr' (.inl (f x))) ∧ ∀ i, f (G.base i) = G'.base i := by
  obtain ⟨hw, hy, hb⟩ := ring_rigid G G' hs cr cr' h1 h2 h1' h2' h hh i₀ h0
  have hl : ∀ x, ∃ x', h (.inl x) = .inl x' := by
    intro x
    rcases hx : h (.inl x) with x' | y
    · exact ⟨x', rfl⟩
    · rw [← hy y] at hx; cases h.injective hx
  have hl' : ∀ x', ∃ x, h (.inl x) = .inl x' := by
    intro x'
    obtain ⟨x | y, hx⟩ := h.surjective (.inl x')
    · exact ⟨x, hx⟩
    · rw [hy] at hx; cases hx
  choose f hf using hl
  have hbij : Function.Bijective f := by
    constructor
    · intro x y hxy
      have : h (.inl x) = h (.inl y) := by rw [hf, hf, hxy]
      exact Sum.inl.inj (h.injective this)
    · intro x'
      obtain ⟨x, hx⟩ := hl' x'
      exact ⟨x, Sum.inl.inj ((hf x).symm.trans hx)⟩
  have hfb : ∀ i, f (G.base i) = G'.base i := fun i => Sum.inl.inj ((hf _).symm.trans (hb i))
  refine ⟨hw, Equiv.ofBijective f hbij, fun x => ?_, fun x => ?_, fun x => ?_, hfb⟩
  · have := hh.flip (.inl x)
    rw [hf] at this
    change h (.inl (G.a x)) = .inl (G'.a (f x)) at this
    rw [hf] at this
    exact Sum.inl.inj this
  · change f (G.p x) = G'.p (f x)
    by_cases hx : ∃ i, G.base i = x
    · obtain ⟨i, rfl⟩ := hx
      rw [hfb]
      have hB : G.HasBlue → ∀ i, f (G.b i) = G'.b i := by
        rintro ⟨j, hj⟩ i
        refine G.ind_bwd (Q := fun i => f (G.b i) = G'.b i) (fun i hi => ?_) (j := j)
          (by rw [(G.b_true j hj).1, (G'.b_true j (hw ▸ hj)).1, hfb]) i
        cases hwi : G.w i
        · rw [← G.b_false i hwi, ← G'.b_false i (hw ▸ hwi), ← hs]; exact hi
        · rw [(G.b_true i hwi).1, (G'.b_true i (hw ▸ hwi)).1, hfb]
      have hR : G.HasRed → ∀ i, f (G.r i) = G'.r i := by
        rintro ⟨j, hj⟩ i
        refine G.ind_fwd (Q := fun i => f (G.r i) = G'.r i) (fun i hi => ?_) (j := G.s j)
          (by rw [(G.r_false j hj).1, hfb, hs, (G'.r_false j (hw ▸ hj)).1]) i
        cases hwi : G.w i
        · rw [(G.r_false i hwi).1, hfb, hs, (G'.r_false i (hw ▸ hwi)).1]
        · rw [G.r_true i hwi, hs, G'.r_true i (hw ▸ hwi)]; exact hi
      cases hwi : G.w i
      · rw [(G.r_false i hwi).2, (G'.r_false i (hw ▸ hwi)).2, hR ⟨i, hwi⟩]
      · rw [← (G.b_true i hwi).2, ← (G'.b_true i (hw ▸ hwi)).2, hB ⟨i, hwi⟩, hs]
    · have hx1 : ∀ i, G.base i ≠ x := fun i hi => hx ⟨i, hi⟩
      have hx2 : ∀ i, G'.base i ≠ f x := by
        intro i hi
        rw [← hfb] at hi
        exact hx1 i (hbij.1 hi)
      have := hh.face (.inl x)
      rw [hf, G.gNext_out x hx1, G'.gNext_out _ hx2, hf] at this
      exact Sum.inl.inj this
  · have := hh.cross (.inl x)
    rw [hf] at this
    exact this

/-- Restriction of a side-preserving isomorphism to one disk. -/
theorem disk_unique {k : ℕ} (D D' : Disk k) (e : DiskDart D ≃ DiskDart D')
    (h : Iso (dA D) (dP D) (diskCrossed D) (dA D') (dP D') (diskCrossed D') e)
    (hb : 0 < k → ∃ (m : ℕ) (d : DiskDart D) (d' : DiskDart D'), boundaryDart D m = some d ∧ boundaryDart D' m = some d' ∧ e d = d') :
    D = D' := by
  rcases D with u | D <;> rcases D' with u' | D'
  · exact congrArg Sum.inl (Subsingleton.elim u u')
  · exact (Nat.ne_of_gt D'.2.property.1 u.2).elim
  · exact (Nat.ne_of_gt D.2.property.1 u'.2).elim
  · congr 1
    refine disk_ext D D' e ⟨h.flip, h.face, h.cross⟩ ?_
    obtain ⟨m, d, d', h1, h2, h3⟩ := hb D.2.property.1
    cases h1; cases h2
    have hc : Function.Semiconj e (dP (.inr D)) (dP (.inr D')) := h.face
    have := (hc.iterate_right m).eq (root D.1)
    exact ((dP (.inr D')).injective.iterate m) (this.symm.trans h3)

#print axioms outer_iso
#print axioms disk_unique
end CriticalFK.P84
