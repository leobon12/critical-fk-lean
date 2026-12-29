import CriticalFK.F13Pseudo
import CriticalFK.F13Separation

open Set Filter Topology TopologicalSpace MeasureTheory Metric

namespace CriticalFK.F13

/-- The ambient GHP distance descends to measure-preserving isometry classes. -/
noncomputable def quotientDist : GHPspace → GHPspace → ℝ :=
  Quotient.lift₂ (fun X Y : CompactMM => ghpDist X.measure Y.measure)
    (fun _ _ _ _ h k => ghpDist_congr h k)

@[simp] theorem quotientDist_toGHPspace (X Y : CompactMM) :
    quotientDist (toGHPspace X) (toGHPspace Y) = ghpDist X.measure Y.measure := rfl

noncomputable instance ghpMetric : MetricSpace GHPspace where
  dist := quotientDist
  dist_self := by
    intro x
    induction x using Quotient.inductionOn with | _ X => exact ghpDist_self X
  dist_comm := by
    intro x y
    induction x, y using Quotient.inductionOn₂ with | _ X Y => exact ghpDist_comm X Y
  dist_triangle := by
    intro x y z
    induction x, y, z using Quotient.inductionOn₃ with | _ X Y Z => exact ghpDist_triangle X Y Z
  eq_of_dist_eq_zero := by
    intro x y
    induction x, y using Quotient.inductionOn₂ with
    | _ X Y =>
      intro h
      exact Quotient.sound (measureIsometry_of_ghpDist_zero_core X Y h)

@[simp] theorem dist_toGHPspace (X Y : CompactMM) :
    dist (toGHPspace X) (toGHPspace Y) = ghpDist X.measure Y.measure := rfl

/-- The quotient carries the genuine Gromov--Hausdorff--Prokhorov metric. -/
theorem ghp_metric : ∃ m : MetricSpace GHPspace, ∀ X Y : CompactMM,
    @dist GHPspace m.toDist (toGHPspace X) (toGHPspace Y) =
      ghpDist X.measure Y.measure :=
  ⟨ghpMetric, fun _ _ => rfl⟩

noncomputable instance ghpMeasurable : MeasurableSpace GHPspace := borel GHPspace
instance ghpBorel : BorelSpace GHPspace := ⟨rfl⟩

theorem ghp_borel_core : (inferInstance : MeasurableSpace GHPspace) = borel GHPspace := rfl

theorem dist_eq_out (x y : GHPspace) :
    dist x y = ghpDist (Quotient.out x).measure (Quotient.out y).measure := by
  conv_lhs => rw [← Quotient.out_eq x, ← Quotient.out_eq y]
  rfl

theorem toGHPspace_eq_iff (X Y : CompactMM) :
    toGHPspace X = toGHPspace Y ↔ MeasureIsometry X Y := Quotient.eq

/-- Distances to a fixed compact measured space test convergence of classes. -/
theorem toGHPspace_tendsto_iff_core (X : ℕ → CompactMM) (Y : CompactMM) :
    Tendsto (fun n => toGHPspace (X n)) atTop (𝓝 (toGHPspace Y)) ↔
      Tendsto (fun n => ghpEDist (X n).measure Y.measure) atTop (𝓝 0) := by
  rw [tendsto_iff_dist_tendsto_zero]
  exact ghp_real_convergence_iff (fun n => (X n).measure) Y.measure

end CriticalFK.F13
