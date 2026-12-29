import CriticalFK.P12SequenceMetric

noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ZeroAtInfty

namespace CriticalFK.P12
variable {α : Type*} [MetricSpace α] {W : Weight α}

lemma representations_close {m n : Config W} {f g : Seq W}
    (R : Representation m f) (S : Representation n g) (ε : ℝ) (hε : 0 < ε)
    (H : Matches (fun a : Pos W => W.w a.val) ε m.mult n.mult) :
    ∃ σ : Equiv.Perm ℕ, dist f (seqPerm g σ) ≤ 4 * ε := by
  classical
  obtain ⟨U, V, e, hd, hU, hV⟩ := matches_iff_partial.mp H
  let A : Set U := {i | 2 * ε < W.w i.val.val.1.val ∨ 2 * ε < W.w (e i).val.val.1.val}
  have hA : A.Finite :=
    ((m.finite_occurrences (2 * ε) (by positivity)).preimage
      (f := fun i : U => i.val) Subtype.val_injective.injOn).union
    ((n.finite_occurrences (2 * ε) (by positivity)).preimage
      (f := fun i : U => (e i).val) (Subtype.val_injective.comp e.injective).injOn)
  letI : Finite A := hA.to_subtype
  let r : A → ℕ := fun i => R.index i.val.val
  let s : A → ℕ := fun i => S.index (e i.val).val
  have hr : Function.Injective r := R.injective.comp (Subtype.val_injective.comp Subtype.val_injective)
  have hs : Function.Injective s := S.injective.comp
    (Subtype.val_injective.comp (e.injective.comp Subtype.val_injective))
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair r s hr hs
  have hrlarge (k : ℕ) (hk : 2 * ε < Pointed.height W (f k)) : k ∈ Set.range r := by
    obtain ⟨i, hi⟩ := R.covers k ((Pointed.height_pos_iff W _).mp (by linarith))
    have hwi : 2 * ε < W.w i.val.1.val := by
      have hv := R.value i
      rw [hi] at hv
      simpa only [hv, Pointed.height] using hk
    have hiU : i ∈ U := by
      by_contra h
      have hh := hU i h
      linarith
    exact ⟨⟨⟨i, hiU⟩, Or.inl hwi⟩, hi⟩
  have hslarge (k : ℕ) (hk : 2 * ε < Pointed.height W (g k)) : k ∈ Set.range s := by
    obtain ⟨j, hj⟩ := S.covers k ((Pointed.height_pos_iff W _).mp (by linarith))
    have hwj : 2 * ε < W.w j.val.1.val := by
      have hv := S.value j
      rw [hj] at hv
      simpa only [hv, Pointed.height] using hk
    have hjV : j ∈ V := by
      by_contra h
      have hh := hV j h
      linarith
    refine ⟨⟨e.symm ⟨j, hjV⟩, Or.inr ?_⟩, ?_⟩
    · simpa only [e.apply_symm_apply] using hwj
    · change S.index (e (e.symm ⟨j, hjV⟩)).val = k
      rw [e.apply_symm_apply]
      exact hj
  refine ⟨σ, ?_⟩
  change dist f.toBCF (seqPerm g σ).toBCF ≤ 4 * ε
  apply (BoundedContinuousFunction.dist_le (by positivity)).mpr
  intro k
  change dist (f k) (g (σ k)) ≤ 4 * ε
  by_cases hk : k ∈ Set.range r
  · obtain ⟨i, rfl⟩ := hk
    rw [hσ i]
    change dist (f (R.index i.val.val)) (g (S.index (e i.val).val)) ≤ 4 * ε
    rw [R.value, S.value]
    have h := Pointed.dist_some_le W i.val.val.val.1 (e i.val).val.val.1
    have hd' := hd i.val
    change dist i.val.val.val.1.val (e i.val).val.val.1.val ≤ ε at hd'
    linarith
  · have hf : Pointed.height W (f k) ≤ 2 * ε := le_of_not_gt (fun h => hk (hrlarge k h))
    have hg : Pointed.height W (g (σ k)) ≤ 2 * ε := by
      apply le_of_not_gt
      intro h
      obtain ⟨i, hi⟩ := hslarge (σ k) h
      exact hk ⟨i, σ.injective ((hσ i).trans hi)⟩
    exact (Pointed.dist_le_heights W _ _).trans (by linarith)

lemma decode_close (f : Seq W) (n : Config W) (ε : ℝ) (hε : 0 < ε)
    (h : dist (decode f) n < ε) :
    ∃ g : Seq W, decode g = n ∧ dist f g ≤ 4 * ε := by
  obtain ⟨g, ⟨S⟩⟩ := representation_exists n
  obtain ⟨σ, hσ⟩ := representations_close (decodeRep f) S ε hε (Config.match_of_dist_lt h)
  exact ⟨seqPerm g σ, (S.perm σ).decode_eq, hσ⟩

end CriticalFK.P12
