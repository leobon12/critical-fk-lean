import CriticalFK.S12DefsCoding

/-! Compact preterminal cylinders only. The abstract primary tree can retain
full lifetimes, but the lattice convergence statement does NOT test them. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Classical
namespace CriticalFK.S12

/-- Stop and linearly rescale to [0,1], then extend constantly. The zero
fallback is removed by a separate path-coding statement. -/
def cylinderPath (w : SidePath) (h : ℝ≥0) : SidePath :=
  if H : ∃ p : SidePath, ∀ u : ℝ≥0, p u = w (h * min u 1)
  then H.choose else GMCTilings.stepPath 1 (fun _ => 0)

abbrev CylinderNode (k : ℕ) :=
  ℕ × Bool × Bool × ℝ × ℝ≥0∞ × SidePath ×
    (Fin k → Unit ⊕ ℝ) × (Fin k → Unit ⊕ ℕ)

def nodeCylinder (k : ℕ) (h : ℝ≥0) (v : PrimaryNode) : CylinderNode k :=
  (v.1, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2.2.1,
    cylinderPath v.2.2.2.2.2.2.1 h,
    (fun i => v.2.2.2.2.2.2.2.1 i), (fun i => v.2.2.2.2.2.2.2.2 i))

def primaryCylinder {k : ℕ} (a : Fin k → Address) (h : Fin k → ℝ≥0)
    (T : PrimaryInput) : Fin k → Unit ⊕ CylinderNode k :=
  fun i => match T (a i) with
    | .inl _ => .inl ()
    | .inr v => .inr (nodeCylinder k (h i) v)

def JointCodeConvergenceExact {Ω X : Type*} [MeasurableSpace Ω]
    (e : PrimaryExperiment Ω X) : Prop :=
  ∀ k, WeakLimit
    (fun n => (e.law.restrict (e.survival k)).map (fun ω =>
      (primaryCylinder (e.cylinderAddress k) (e.cylinderHorizon k) (e.finiteTree n ω),
        (fun i : Fin (k + 1) => scaledTriangleArea e n ω (e.cylinderAddress k i)),
        (fun i : Fin (k + 1) => e.finiteRead n ω i))))
    ((e.law.restrict (e.survival k)).map (fun ω =>
      (primaryCylinder (e.cylinderAddress k) (e.cylinderHorizon k) (e.tree ω),
        (fun i : Fin (k + 1) => e.area ω (e.cylinderAddress k i)),
        (fun i : Fin (k + 1) => e.limitRead ω i))))

example {k : ℕ} (a : Fin k → Address) (h : Fin k → ℝ≥0) (i : Fin k) :
    primaryCylinder a h emptyPrimary i = .inl () := rfl

end CriticalFK.S12
