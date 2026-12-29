import CriticalFK.S12DefsCylinders

noncomputable section
open MeasureTheory Set
namespace CriticalFK.S12

def DenseOrdinaryTargetsOn (active : Set Address) (ordinary : Address → Set ℝ)
    (targets : Address → ℕ → ℝ) : Prop :=
  (∀ a ∈ active, ∀ n, targets a n ∈ ordinary a ∩ Ioo 0 1) ∧
  ∀ a ∈ active, ∀ u v, 0 ≤ u → u < v → v ≤ 1 → ∃ n, targets a n ∈ Ioo u v

def activeCallers {Ω X : Type*} [MeasurableSpace Ω]
    (e : PrimaryExperiment Ω X) (ω : Ω) : Set Address :=
  {a | (∃ node, e.tree ω a = .inr node) ∧ FreshBirth e ω a ∧ 0 < e.perimeter ω a}

example (ordinary : Address → Set ℝ) (targets : Address → ℕ → ℝ) :
    DenseOrdinaryTargetsOn ∅ ordinary targets := by simp [DenseOrdinaryTargetsOn]

/-- The provisional global predicate is impossible if even one unused
address has no ordinary targets. This is the reason for the repaired domain. -/
theorem not_dense_at_empty (ordinary : Address → Set ℝ) (targets : Address → ℕ → ℝ)
    (a : Address) (h : ordinary a = ∅) : ¬ DenseOrdinaryTargets ordinary targets := by
  intro hd
  have hm := (hd.1 a 0).1
  simpa [h] using hm

end CriticalFK.S12
