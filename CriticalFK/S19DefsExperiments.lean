import CriticalFK.S19DefsEndpoint
import CriticalFK.S19DefsTree

noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology Classical
namespace CriticalFK.S19

def incidenceDegree {n : ℕ+} (σ : ST1.Rotation n) (a : ST1.Dart n) : ℕ :=
  (Finset.univ.filter fun b =>
    (ST1.vertexGraph σ).connectedComponentMk b =
      (ST1.vertexGraph σ).connectedComponentMk a).card

def DegreeBound {n : ℕ+} (x : ST1.F n) (D : ℝ) : Prop :=
  let σ := (ST1.representative x).1.val
  ∀ a, (incidenceDegree σ a : ℝ) ≤ D ∧
    (incidenceDegree (ST1.faceRotation σ) a : ℝ) ≤ D

/-- Geometric reader parameters, explicitly supplied until the occurrence
uniformization bridge is published. There are no law/geometry theorem fields. -/
structure SegmentExperiment where
  realization : (p : ℕ) → DiskRealization p
  geometry : (p : ℕ) → (S03.Disk p × (ℕ → Bool)) → SegmentGeometry ST1.Sphere ℕ
  quantiles : ℕ → ℝ
  xi : ℝ

def ComponentInterval (g : SegmentGeometry ST1.Sphere ℕ) (j : ℕ)
    (t l r : ℝ) : Prop :=
  connectedComponentIn {u | u ∈ Icc 0 g.lifetime ∧
    g.trajectory u ∈ (g.candidates j).side} t = Ioo l r

def Recurrence (e : Exponents) (C : ℝ) (J : ℕ) (scale L : ℝ)
    (k N : ℕ) (omega : ℕ → ℝ) : Prop :=
  omega N ≤ C * omega (⌊e.a * N⌋₊ - J) +
    C * Real.exp (e.tau * (e.b - 1) * N) * omega (⌊e.b * N⌋₊ - J) +
    C * Real.exp ((e.b - 1) * N) * (scale * Real.exp (-e.s * (k + N)) + L)

/-- Explicit deterministic cost reader conditions. These are elementary
metric/path compatibility, not a probabilistic estimate. The last clause speaks only about codes which
are separators: for arbitrary lists of sites it would bound the diameter of the trunk (`P1257.joinReader_collapse`). -/
def JoinReader (g : SegmentGeometry ST1.Sphere ℕ) (L : ℝ) : Prop :=
  (∀ u v w, g.distance u w ≤ g.distance u v + g.distance v w) ∧
  (∀ u v, g.distance u v = g.distance v u) ∧
  (∀ u, g.distance u u = 0) ∧
  (∀ u ∈ Icc 0 g.lifetime, ∀ v ∈ Icc 0 g.lifetime,
    |u-v| ≤ 1 → g.distance (g.blue u) (g.blue v) ≤ L) ∧
  (∀ j u v, ValidSeparator g (g.candidates j) →
    g.trajectory u ∈ (g.candidates j).realTrace →
    g.trajectory v ∈ (g.candidates j).realTrace →
    g.distance (g.blue u) (g.blue v) ≤ separatorCost (g.candidates j) + 2 * L)

def proposedBound (e : Exponents) (scale : ℝ) (k N : ℕ) : ℝ :=
  scale * Real.exp (-e.rho * (k + N))

end CriticalFK.S19
