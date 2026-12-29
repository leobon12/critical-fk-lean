import CriticalFK.S10DefsPalm

/-! Checks of the collection selector used by the preliminary coupling.
The exact multiplicities are consistent on valid systems, unique when they
exist, and genuinely exclude an infinitely repeated nonconstant wall. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal Classical

namespace CriticalFK.P203
open CriticalFK.S10

theorem enumerates_unique {S : WallSystem} {Γ Δ : ST3.LoopCollection}
    (hΓ : Enumerates S Γ) (hΔ : Enumerates S Δ) : Γ = Δ := by
  have hm : Γ.multiplicity = Δ.multiplicity := by
    funext L
    exact ENat.natCast_inj.mp ((hΓ L).trans (hΔ L).symm)
  cases Γ
  cases Δ
  cases hm
  rfl

theorem unmarked_eq_of_enumerates {S : WallSystem} {Γ : ST3.LoopCollection}
    (h : Enumerates S Γ) : unmarked S = Γ :=
  enumerates_unique (Classical.epsilon_spec ⟨Γ, h⟩) h

theorem valid_has_enumerated_collection {p : Bool} {S : WallSystem}
    (hS : ValidSystem p S) : ∃ Γ : ST3.LoopCollection, Enumerates S Γ := by
  let m : ST3.NonconstantLoop → ℕ := fun L =>
    if ∃ n W, S n = some W ∧ W.loop = L.val then 1 else 0
  have hm : ∀ ε : ℝ, 0 < ε →
      {L | ε < L.val.diameter ∧ m L ≠ 0}.Finite := by
    intro ε hε
    have hslots := hS.2.2.1 ε hε
    have himage := hslots.image (fun n => (selectedWall S n).loop)
    apply (himage.preimage (f := Subtype.val) Subtype.val_injective.injOn).subset
    rintro L ⟨hεL, hL⟩
    have hex : ∃ n W, S n = some W ∧ W.loop = L.val := by
      by_contra hn
      exact hL (ite_eq_right hn)
    obtain ⟨n, W, hn, hW⟩ := hex
    refine ⟨n, ⟨W, hn, ?_⟩, ?_⟩
    · simpa only [hW] using hεL.le
    · simp only [selectedWall, hn, Option.getD_some, hW]
  refine ⟨⟨m, hm⟩, ?_⟩
  intro L
  change (m L : ℕ∞) = _
  by_cases hex : ∃ n W, S n = some W ∧ W.loop = L.val
  · obtain ⟨n, W, hn, hW⟩ := hex
    have hset : {j | ∃ V, S j = some V ∧ V.loop = L.val} = {n} := by
      ext j
      constructor
      · rintro ⟨V, hj, hV⟩
        exact hS.2.1 j n V W hj hn (hV.trans hW.symm)
      · intro hj
        have he : j = n := hj
        subst j
        exact ⟨W, hn, hW⟩
    rw [hset, encard_singleton]
    simp only [m, ite_eq_left (show ∃ n W, S n = some W ∧ W.loop = L.val from
      ⟨n, W, hn, hW⟩), Nat.cast_one]
  · have hset : {j | ∃ V, S j = some V ∧ V.loop = L.val} = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro j hj
      exact hex ⟨j, hj⟩
    simp only [m, ite_eq_right hex, Nat.cast_zero, hset, encard_empty]

theorem valid_enumerates_unmarked {p : Bool} {S : WallSystem}
    (hS : ValidSystem p S) : Enumerates S (unmarked S) :=
  Classical.epsilon_spec (valid_has_enumerated_collection hS)

theorem empty_unmarked : unmarked (fun _ => none) = ST3.emptyCollection := by
  apply unmarked_eq_of_enumerates
  intro L
  simp [ST3.emptyCollection]

theorem repeated_nonconstant_wall_not_enumerable (W : S10.Wall)
    (hW : 0 < W.loop.diameter) :
    ¬ ∃ Γ : ST3.LoopCollection, Enumerates (fun _ => some W) Γ := by
  rintro ⟨Γ, hΓ⟩
  have h := hΓ ⟨W.loop, hW⟩
  have hset : {n : ℕ | ∃ V, some W = some V ∧ V.loop = W.loop} = univ := by
    ext n
    simp
  rw [hset] at h
  simp at h

end CriticalFK.P203
