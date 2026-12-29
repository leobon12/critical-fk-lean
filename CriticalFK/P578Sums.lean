import CriticalFK.P578PlanDefs
import CriticalFK.P397Laws

/-! Sums over finite marked words: cutting at fixed lengths, and one large step. -/
noncomputable section
open MeasureTheory Set
open scoped Classical BigOperators ENNReal
namespace CriticalFK.P578
open CriticalFK.I01

theorem wordMass_append (u v : List Move) : wordMass (u ++ v) = wordMass u * wordMass v := by
  simp [wordMass]

theorem wordMass_cons (m : Move) (v : List Move) : wordMass (m :: v) = moveMass m * wordMass v := by
  simp [wordMass]

theorem wsum_append (u v : List Move) (a : Fin 2) : wsum (u ++ v) a = wsum u a + wsum v a := by
  simp [wsum]

theorem wsum_nil (a : Fin 2) : wsum [] a = 0 := rfl

/-- A sum over an injective family of indices is at most the whole sum. -/
theorem tsum_family_le {I X : Type*} (S : I → Prop) (W : I → X)
    (hinj : ∀ i j, S i → S j → W i = W j → i = j) (H : X → ℝ≥0∞) :
    ∑' i, (if S i then H (W i) else 0) ≤ ∑' x, H x := by
  have h1 : ∑' i, (if S i then H (W i) else 0) = ∑' i : {i // S i}, H (W i) := by
    refine Eq.trans ?_ (tsum_subtype {i | S i} (fun i => H (W i))).symm
    exact tsum_congr fun i => by simp [Set.indicator_apply]
  rw [h1]
  exact ENNReal.tsum_comp_le_tsum_of_injective
    (f := fun i : {i // S i} => W i) (fun i j h => Subtype.ext (hinj _ _ i.2 j.2 h)) H

/-- Splitting a word at the fixed length `n`. -/
theorem tsum_append_le (n : ℕ) (K : List Move → ℝ≥0∞) :
    ∑' u : List Move, ∑' v : List Move, (if u.length = n then K (u ++ v) else 0) ≤ ∑' w, K w := by
  rw [← ENNReal.tsum_prod (f := fun u v : List Move => if u.length = n then K (u ++ v) else 0)]
  refine le_trans (le_of_eq (tsum_congr fun p => by congr))
    (tsum_family_le (fun p : List Move × List Move => p.1.length = n)
      (fun p => p.1 ++ p.2) ?_ K)
  rintro ⟨a,b⟩ ⟨c,d⟩ h1 h2 h
  obtain ⟨rfl,rfl⟩ := List.append_inj h (h1.trans h2.symm)
  rfl

/-- Splitting at the only step with a property `big`. -/
theorem tsum_step_le (big : Move → Prop) (K : List Move → ℝ≥0∞) :
    ∑' u : List Move, ∑' v : List Move, ∑' m : Move,
      (if (∀ x ∈ u, ¬ big x) ∧ (∀ x ∈ v, ¬ big x) ∧ big m then K (u ++ m :: v) else 0) ≤
      ∑' w, K w := by
  have h : ∀ u : List Move, ∑' v : List Move, ∑' m : Move,
      (if (∀ x ∈ u, ¬ big x) ∧ (∀ x ∈ v, ¬ big x) ∧ big m then K (u ++ m :: v) else 0) =
      ∑' q : List Move × Move, (if (∀ x ∈ u, ¬ big x) ∧ (∀ x ∈ q.1, ¬ big x) ∧ big q.2
        then K (u ++ q.2 :: q.1) else 0) := fun u =>
    (ENNReal.tsum_prod (f := fun (v : List Move) (m : Move) =>
      if (∀ x ∈ u, ¬ big x) ∧ (∀ x ∈ v, ¬ big x) ∧ big m then K (u ++ m :: v) else 0)).symm
  simp_rw [h]
  rw [← ENNReal.tsum_prod (f := fun (u : List Move) (q : List Move × Move) =>
      if (∀ x ∈ u, ¬ big x) ∧ (∀ x ∈ q.1, ¬ big x) ∧ big q.2 then K (u ++ q.2 :: q.1) else 0)]
  refine le_trans (le_of_eq (tsum_congr fun p => by congr))
    (tsum_family_le (fun p : List Move × (List Move × Move) =>
      (∀ x ∈ p.1, ¬ big x) ∧ (∀ x ∈ p.2.1, ¬ big x) ∧ big p.2.2)
      (fun p => p.1 ++ p.2.2 :: p.2.1) ?_ K)
  rintro ⟨a,b,m⟩ ⟨c,d,n⟩ ⟨h1,h2,h3⟩ ⟨k1,k2,k3⟩ h
  dsimp only at h1 h2 h3 k1 k2 k3 h
  rcases List.append_eq_append_iff.mp h with ⟨t,ht,h'⟩ | ⟨t,ht,h'⟩
  · cases t with
    | nil => simp only [List.append_nil, List.nil_append, List.cons.injEq] at ht h'
             obtain ⟨rfl,rfl⟩ := h'; subst ht; rfl
    | cons x t =>
      simp only [List.cons_append, List.cons.injEq] at h'
      exact (k1 m (by rw [ht, h'.1]; simp) h3).elim
  · cases t with
    | nil => simp only [List.append_nil, List.nil_append, List.cons.injEq] at ht h'
             obtain ⟨rfl,rfl⟩ := h'; subst ht; rfl
    | cons x t =>
      simp only [List.cons_append, List.cons.injEq] at h'
      exact (h1 n (by rw [ht, h'.1]; simp) k3).elim

theorem moveMass_eq (g : F14.Step) (F : S08.Filling) :
    moveMass (g,F) = if h : F.1 = g.child then S20.markedMass g * S03.criticalDisk F.1 {F.2}
      else 0 := by
  obtain ⟨q,D⟩ := F
  unfold moveMass S20.markedContentLaw
  rw [Measure.sum_apply _ (MeasurableSet.of_discrete), tsum_eq_single g]
  · rw [Measure.smul_apply, Measure.map_apply (measurable_of_countable _) (MeasurableSet.of_discrete)]
    split_ifs with h
    · dsimp only at h; subst h
      rw [smul_eq_mul]; congr 2
      ext E; simp
    · rw [smul_eq_mul]
      have : (fun D : S03.Disk g.child => (g, (⟨g.child, D⟩ : S20.DiskPayload))) ⁻¹' {(g,⟨q,D⟩)} = ∅ := by
        ext E
        simp only [mem_preimage, mem_singleton_iff, Prod.mk.injEq, true_and, mem_empty_iff_false,
          iff_false]
        intro hh; exact h (congrArg Sigma.fst hh).symm
      rw [this, measure_empty, mul_zero]
  · intro b hb
    rw [Measure.smul_apply, Measure.map_apply (measurable_of_countable _) (MeasurableSet.of_discrete)]
    have : (fun D : S03.Disk b.child => (b, (⟨b.child, D⟩ : S20.DiskPayload))) ⁻¹' {(g,⟨q,D⟩)} = ∅ := by
      ext E
      simp only [mem_preimage, mem_singleton_iff, Prod.mk.injEq, mem_empty_iff_false,
        iff_false]
      exact fun hh => hb hh.1
    rw [this, measure_empty, smul_zero]

/-- Sum over the moves: first the marked step, then its critical filling. -/
theorem tsum_moves (h : Move → ℝ≥0∞) :
    ∑' m, moveMass m * h m = ∑' g : F14.Step, S20.markedMass g *
      ∫⁻ D, h (g,⟨g.child,D⟩) ∂S03.criticalDisk g.child := by
  have e : ∑' m, moveMass m * h m = ∫⁻ m, h m ∂S20.markedContentLaw := by
    rw [lintegral_countable']
    exact tsum_congr fun m => mul_comm _ _
  rw [e, S20.markedContentLaw, lintegral_sum_measure]
  refine tsum_congr fun g => ?_
  rw [lintegral_smul_measure, lintegral_map (measurable_of_countable _) (measurable_of_countable _)]
  rfl

end CriticalFK.P578
