import CriticalFK.P480Reroot

/-! P651: the occurrence rerooting is a weight-preserving permutation of disks. -/
noncomputable section
open MeasureTheory Set
open scoped Classical ENNReal
namespace CriticalFK.P651
open S03

/-- The two finite rerooting predicates describe the same dart identification. -/
theorem isReroot_iff {p i : ℕ} (D E : Disk p) :
    I01.IsReroot D E i ↔ P480.Rer i ⟨p, E⟩ ⟨p, D⟩ := by
  by_cases hp : p = 0
  · subst p
    have he : D = E := (P71.disk_zero D).trans (P71.disk_zero E).symm
    subst E
    rw [P71.disk_zero D]
    constructor
    · intro _
      exact ⟨Equiv.refl _, rfl, fun a => Fin.elim0 a, fun a => Fin.elim0 a,
        fun a => Fin.elim0 a, fun m hm => by exact (Nat.not_lt_zero m hm).elim⟩
    · intro _
      simp [I01.IsReroot]
  · cases D with
    | inl u => exact (hp u.2).elim
    | inr D =>
      cases E with
      | inl u => exact (hp u.2).elim
      | inr E =>
        simp only [I01.IsReroot, hp, ↓reduceIte]
        constructor
        · rintro ⟨r, hr, e, hf, hn, hc, hroot, _⟩
          have hroot' : e (ST1.root E.1) = (P480.nu D)^[i] (ST1.root D.1) := by
            have h1 := Option.some.inj hr
            have h2 := Option.some.inj hroot
            exact h2.trans h1.symm
          exact P480.rer_of E D e ⟨hf, hn, hc⟩ hroot'
        · rintro ⟨e, _, hf, hn, hc, hb⟩
          refine ⟨(P480.nu D)^[i] (ST1.root D.1), rfl, e, hf, hn, hc, ?_, ?_⟩
          · have h := hb 0 (Nat.pos_of_ne_zero hp)
            change (boundaryDart (.inr E) 0).map e =
              boundaryDart (.inr D) ((0 + i) % p) at h
            rw [Nat.zero_add, P480.bd_period D i, P480.bd_inr D i] at h
            exact h
          · intro m hm
            have h := hb m hm
            change (boundaryDart (.inr E) m).map e =
              boundaryDart (.inr D) ((m + i) % p) at h
            rw [P480.bd_period D (m + i), P480.bd_inr D (m + i),
              Function.iterate_add_apply] at h
            exact h

/-- The optional selector always succeeds, including the point disk. -/
theorem reroot_exists {p : ℕ} (D : Disk p) (i : ℕ) : ∃ E, I01.IsReroot D E i := by
  obtain ⟨⟨q, E⟩, h⟩ := P480.rer_exists i ⟨p, D⟩
  have hp : q = p := h.per
  subst q
  exact ⟨E, (isReroot_iff D E).2 h⟩

theorem reroot_spec {p : ℕ} (D : Disk p) (i : ℕ) :
    P480.Rer i ⟨p, (I01.reroot D i).getD D⟩ ⟨p, D⟩ := by
  have h := reroot_exists D i
  simpa only [I01.reroot, dite_eq_left h, Option.getD_some] using
    (isReroot_iff D h.choose).1 h.choose_spec

/-- Rerooting is bijective at every perimeter, without a normalization assumption. -/
theorem reroot_bijective (p i : ℕ) :
    Function.Bijective (fun D : Disk p => (I01.reroot D i).getD D) := by
  constructor
  · intro D E h
    dsimp only at h
    have hd := reroot_spec D i
    have he := reroot_spec E i
    rw [h] at hd
    have heq := hd.right_unique he
    exact eq_of_heq (Sigma.mk.inj heq).2
  · intro E
    obtain ⟨⟨q, D⟩, h⟩ := P480.rer_source i ⟨p, E⟩
    have hp : p = q := h.per
    subst q
    refine ⟨D, ?_⟩
    have heq := (reroot_spec D i).left_unique h
    exact eq_of_heq (Sigma.mk.inj heq).2

theorem reroot_weight {p : ℕ} (D : Disk p) (i : ℕ) (x : ℝ) :
    diskWeight x ((I01.reroot D i).getD D) = diskWeight x D := by
  obtain ⟨r, h⟩ := reroot_spec D i
  exact P480.iso_weight _ _ r (P480.rer_iso h) x

/-- Every Boltzmann disk law is invariant, even if its partition function is zero or infinite. -/
theorem boltzmann_reroot (p i : ℕ) (x : ℝ) :
    (boltzmannDisk p x).map (fun D => (I01.reroot D i).getD D) = boltzmannDisk p x := by
  let f : Disk p → Disk p := fun D => (I01.reroot D i).getD D
  have hf := reroot_bijective p i
  refine Measure.ext_of_singleton fun E => ?_
  obtain ⟨D, rfl⟩ := hf.surjective E
  have hpre : f ⁻¹' {f D} = {D} := by
    ext a
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact hf.injective.eq_iff
  rw [Measure.map_apply (measurable_of_countable f) (measurableSet_singleton _), hpre,
    P71.boltzmann_atom, P71.boltzmann_atom, reroot_weight]

end CriticalFK.P651
