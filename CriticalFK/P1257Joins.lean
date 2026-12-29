import CriticalFK.S19DefsExperiments
import CriticalFK.I01DefsSegments

/-! P1257: the repaired join reader: the last clause only for
valid separators; and the experiment of an arbitrary geometry of critical disks. -/
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Classical Topology
namespace CriticalFK.P1257
open S19

/-- `S19.JoinReader` with `ValidSeparator` in its last clause. -/
def Joins (g : SegmentGeometry ST1.Sphere ℕ) (L : ℝ) : Prop :=
  (∀ u v w, g.distance u w ≤ g.distance u v + g.distance v w) ∧
  (∀ u v, g.distance u v = g.distance v u) ∧
  (∀ u, g.distance u u = 0) ∧
  (∀ u ∈ Icc 0 g.lifetime, ∀ v ∈ Icc 0 g.lifetime,
    |u-v| ≤ 1 → g.distance (g.blue u) (g.blue v) ≤ L) ∧
  (∀ j u v, ValidSeparator g (g.candidates j) →
    g.trajectory u ∈ (g.candidates j).realTrace →
    g.trajectory v ∈ (g.candidates j).realTrace →
    g.distance (g.blue u) (g.blue v) ≤ separatorCost (g.candidates j) + 2 * L)

theorem Joins.of_reader {g : SegmentGeometry ST1.Sphere ℕ} {L : ℝ} (h : JoinReader g L) :
    Joins g L := ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun j u v hv => h.2.2.2.2 j u v hv⟩

/-- A drawing of every critical disk. -/
abbrev Geometry := (p : ℕ) → (S03.Disk p × (ℕ → Bool)) → SegmentGeometry ST1.Sphere ℕ

/-- `I01.segmentExperiment` for an arbitrary drawing. -/
def experiment (G : Geometry) (ξ : ℝ) : SegmentExperiment where
  realization := I01.diskRealization
  geometry := G
  quantiles := I01.A
  xi := ξ

theorem experiment_blue (ξ : ℝ) :
    experiment I01.segmentGeometry ξ = I01.segmentExperiment ξ := rfl

/-- The drawing reads the directions only through the code, and its lifetime is that of the word. -/
structure Drawing (G : Geometry) : Prop where
  code : ∀ p (x y : S03.Disk p × (ℕ → Bool)),
    I01.diskCode x.1 x.2 = I01.diskCode y.1 y.2 → G p x = G p y
  life : ∀ p x, (G p x).lifetime = 0 ∨
    (G p x).lifetime = ((balancedSegment (I01.diskCode x.1 x.2)).word.length : ℝ)

/-- `I01.U10_10_recurrence_real` for one family of drawings (`ell` is the price of an edge which is no
primal edge); the constants do not depend on `ell`. -/
def RecurrenceFor (G : ℝ → Geometry) : Prop :=
  ∀ ξ e c, e.Admissible ξ → c.Admissible → ∃ C > 0, ∃ J N₀ : ℕ,
    ∀ ell p x scale L k N, 0 < scale → 1 ≤ L → N₀ ≤ N → Joins (G ell p x) L →
    BadTimeSuccess (G ell p x) e c scale (F14.segmentBudget p) k N →
    Recurrence e C J scale L k N (joiningModulus (G ell p x) (F14.segmentBudget p))

/-- The bad times do not read `ell`: equality of the sets, for every sample. -/
def SameBad (G : ℝ → Geometry) : Prop :=
  ∀ (ell : ℝ) (q : ℕ) x e c scale T k N,
    badTimes (G ell q x) e c scale T k N = badTimes (G 1 q x) e c scale T k N

end CriticalFK.P1257
