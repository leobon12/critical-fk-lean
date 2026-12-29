import CriticalFK.P1746Cutoffs
import CriticalFK.P373Cut

/-! P1750: a Borel set of parameters. "Some point of a compact satisfies countably many conditions P q ≤ g, the q-th one
only on an open set" is a Borel condition on P and g: finitely many conditions at a time, and the maximum of g on compacts. -/
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1750

theorem measurableSet_exists {X α : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace α] {K : Set X}
    (hK : IsCompact K) {T : ℕ → Set X} (hT : ∀ q, IsOpen (T q)) {g : α → X → ℝ≥0∞} (hg : ∀ a, Continuous (g a))
    (hgm : ∀ C, IsCompact C → Measurable fun a => ⨆ p ∈ C, g a p) {P : α → ℕ → ℝ≥0∞}
    (hP : ∀ q, Measurable fun a => P a q) :
    MeasurableSet {a | ∃ p ∈ K, ∀ q, p ∈ T q → P a q ≤ g a p} := by
  let C : ℕ → Finset ℕ → Set X := fun n S => K ∩ ⋂ q ∈ Finset.range n \ S, (T q)ᶜ
  have hC : ∀ n S, IsCompact (C n S) := fun n S =>
    hK.inter_right (isClosed_biInter fun q _ => (hT q).isClosed_compl)
  have key : {a | ∃ p ∈ K, ∀ q, p ∈ T q → P a q ≤ g a p} =
      ⋂ n, ⋃ S : Finset ℕ, ⋃ (_ : (C n S).Nonempty), ⋂ q ∈ S, {a | P a q ≤ ⨆ p ∈ C n S, g a p} := by
    ext a
    simp only [mem_ofPred_eq, mem_iInter, mem_iUnion]
    constructor
    · rintro ⟨p, hp, h⟩ n
      have hpC : p ∈ C n ((Finset.range n).filter fun q => p ∈ T q) := by
        refine ⟨hp, mem_iInter₂.2 fun q hq hq' => ?_⟩
        rw [Finset.mem_sdiff, Finset.mem_filter] at hq
        exact hq.2 ⟨hq.1, hq'⟩
      exact ⟨_, ⟨p, hpC⟩, fun q hq => (h q (Finset.mem_filter.1 hq).2).trans (le_iSup₂_of_le p hpC le_rfl)⟩
    · intro h
      let Z : ℕ → Set X := fun n => K ∩ ⋂ q ∈ Finset.range n, ((T q)ᶜ ∪ {p | P a q ≤ g a p})
      have hZc : ∀ n, IsClosed (Z n) := fun n => hK.isClosed.inter (isClosed_biInter fun q _ =>
        (hT q).isClosed_compl.union (isClosed_le continuous_const (hg a)))
      have hne : (⋂ n, Z n).Nonempty := by
        refine IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed Z (fun n => ?_) (fun n => ?_)
          (hK.inter_right (isClosed_biInter fun q _ =>
            (hT q).isClosed_compl.union (isClosed_le continuous_const (hg a)))) hZc
        · exact inter_subset_inter_right _ (biInter_subset_biInter_left fun q hq =>
            Finset.mem_range.2 ((Finset.mem_range.1 hq).trans (Nat.lt_succ_self n)))
        · obtain ⟨S, hS, hq⟩ := h n
          obtain ⟨p, hp, hmax⟩ := (hC n S).exists_isMaxOn hS (hg a).continuousOn
          refine ⟨p, hp.1, mem_iInter₂.2 fun q hqn => ?_⟩
          by_cases hqS : q ∈ S
          · exact Or.inr ((hq q hqS).trans (iSup₂_le fun p' hp' => hmax hp'))
          · exact Or.inl (mem_iInter₂.1 hp.2 q (Finset.mem_sdiff.2 ⟨hqn, hqS⟩))
      obtain ⟨p, hp⟩ := hne
      refine ⟨p, (mem_iInter.1 hp 0).1, fun q hq => ?_⟩
      exact (mem_iInter₂.1 (mem_iInter.1 hp (q + 1)).2 q (Finset.mem_range.2 (Nat.lt_succ_self q))).resolve_left
        fun h => h hq
  rw [key]
  exact .iInter fun n => .iUnion fun S => .iUnion fun _ => .biInter S.countable_toSet fun q _ =>
    measurableSet_le (hP q) (hgm _ (hC n S))

/-- Suprema of a random continuous function over a set. -/
theorem measurable_sup {X α : Type*} [TopologicalSpace X] [MeasurableSpace α] [MeasurableSpace C(X, ℝ≥0∞)]
    [BorelSpace C(X, ℝ≥0∞)] {m : α → C(X, ℝ≥0∞)} (hm : Measurable m) (C : Set X) :
    Measurable fun a => ⨆ p ∈ C, m a p := by
  have h : LowerSemicontinuous fun f : C(X, ℝ≥0∞) => ⨆ p ∈ C, f p :=
    lowerSemicontinuous_iSup fun p => lowerSemicontinuous_iSup fun _ => (continuous_eval_const p).lowerSemicontinuous
  exact h.measurable.comp hm

end CriticalFK.P1750
