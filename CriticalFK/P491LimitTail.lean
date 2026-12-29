import CriticalFK.P491LimitLoops

/-! Finite retention of limiting loops and of their child cut lengths. -/
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped Classical
namespace CriticalFK.P491
open S48 ST3

variable {Ω : Type} [MeasurableSpace Ω] {T : TreeSpace Ω} {ω : Ω} {L : LevelData}

def loopJump : LevelLoopIndex T ω → ℕ
  | .inl j => j.val
  | .inr p => p.1.val

lemma limit_loop_tail (hL : Level T ω L) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ i : LevelLoopIndex T ω, N ≤ loopJump i →
      (occurrenceLoop (limitLoops hL i)).diameter < ε := by
  let A := {a : Occurrence (T.disk ω).2 | ε ≤ (occurrenceLoop a).diameter}
  have hA : A.Finite := large_occurrences_finite _ hε
  have hb := (hA.image (fun a => loopJump ((limitLoops hL).symm a))).bddAbove
  obtain ⟨N,hN⟩ := hb
  refine ⟨N+1,fun i hi => ?_⟩
  by_contra hn
  have hh := hN (mem_image_of_mem (fun a => loopJump ((limitLoops hL).symm a))
    (show limitLoops hL i ∈ A from le_of_not_gt hn))
  simp only [Equiv.symm_apply_apply] at hh
  omega

lemma child_cut_bound (hL : Level T ω L) (j : PresentJump T ω) {τ : ℝ} (hτ : 0 < τ) :
    ∃ C ≥ 0, ∀ i : Occurrence (T.disk (T.shift j.val ω)).2,
      τ ≤ (occurrenceLoop (limitLoops hL (.inr ⟨j,i⟩))).diameter →
      |cutLength (T.disk (T.shift j.val ω)).1.1 (occurrenceLoop i)| ≤ C := by
  have hi : Function.Injective (fun i => limitLoops hL (.inr ⟨j,i⟩)) := by
    intro a b he
    exact eq_of_heq (Sigma.mk.inj (Sum.inr.inj ((limitLoops hL).injective he))).2
  have hf := (large_occurrences_finite (T.disk ω) hτ).preimage hi.injOn
  let A := {i : Occurrence (T.disk (T.shift j.val ω)).2 |
    τ ≤ (occurrenceLoop (limitLoops hL (.inr ⟨j,i⟩))).diameter}
  have hA : A.Finite := hf
  refine ⟨∑ i ∈ hA.toFinset, |cutLength (T.disk (T.shift j.val ω)).1.1 (occurrenceLoop i)|,
    Finset.sum_nonneg (fun _ _ => abs_nonneg _),fun i hi => ?_⟩
  apply Finset.single_le_sum (f := fun i => |cutLength (T.disk (T.shift j.val ω)).1.1 (occurrenceLoop i)|)
  · intro i _; exact abs_nonneg _
  · exact hA.mem_toFinset.mpr hi

end CriticalFK.P491
