import CriticalFK.S17DefsBudgets
import CriticalFK.ST1Geometry
import Mathlib.Topology.MetricSpace.HausdorffDistance

noncomputable section
open Set Filter MeasureTheory Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.S17

/-- Measurability is explicit at use, with countable finite-walk carriers. -/
def MeasurableReader {Ω O W} [MeasurableSpace Ω] (E : PassageData Ω O W) : Prop :=
  (∀ j, Countable (W j)) ∧
    (∀ j w, MeasurableSet {ω | E.available ω j w}) ∧
    (∀ j w, Measurable (fun ω => E.edges ω j w)) ∧
    (∀ j w t, Measurable (fun ω => E.draw ω j w t)) ∧
    ∀ j w a, Measurable (fun ω => E.vertex ω j w a)

/-- Ordered cuts describe the actual intervening portion of the same walk. -/
def OrderedWalkLaws {Ω O W} (E : PassageData Ω O W) : Prop :=
  E.WalkLaws ∧ ∀ ω j w, E.available ω j w →
    (E.edges ω j w = 0 → ∀ s, E.draw ω j w s = E.draw ω j w 0) ∧
    (0 < E.edges ω j w → ∃ t : Fin (E.edges ω j w + 1) → unitInterval,
      Monotone t ∧ t 0 = 0 ∧ t (Fin.last _) = 1 ∧
      (∀ a, E.vertex ω j w a.val = E.draw ω j w (t a)) ∧
      ∀ a b, a ≤ b →
        range (E.draw ω j (E.part j w a.val b.val)) = E.draw ω j w '' Icc (t a) (t b))

def EdgeMeshAt {Ω O W} (E : PassageData Ω O W) (ω : Ω) (j : ℕ) (m : ℝ) : Prop :=
  ∀ w, E.available ω j w → ∀ a < E.edges ω j w, ∀ s t : unitInterval,
    dist (E.draw ω j (E.part j w a (a + 1)) s)
      (E.draw ω j (E.part j w a (a + 1)) t) ≤ m

def VanishingEdgeMesh {Ω O W} (E : PassageData Ω O W) (ω : Ω) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, EdgeMeshAt E ω j ε

/-- Set-valued coordinates use the countable hit-or-miss sigma algebra of closed
ranges. On coherent compact ranges this is the usual hyperspace Borel algebra. -/
def recordCode {O : Window} (r : CertificateRecord O) :=
  (r.point, r.spent, fun a b (q : P02.RationalDisk) =>
    decide (∃ x ∈ r.subrange a b, x.1 ∈ (P02.diskWindow q : Set ℂ)))

instance recordMeasurableSpace (O : Window) : MeasurableSpace (CertificateRecord O) :=
  MeasurableSpace.comap recordCode inferInstance

/-- Actual ST1 flag images, in any compatible metric realization of the sphere.
This adapter does not choose a new uniformization or a new finite-map object. -/
def flagImage {n : ℕ+} {X : Type*} (M : ST1.PlanarMap n)
    (φ : ST1.FlagSphere M.val → X) (t : ST1.Flag n) : Set X :=
  range (fun p => φ (ST1.flagInclusion M.val t p))

def FlagMeshAt {n : ℕ+} {X : Type*} [PseudoMetricSpace X] (M : ST1.PlanarMap n)
    (φ : ST1.FlagSphere M.val → X) (m : ℝ) : Prop :=
  ∀ t, ∀ x ∈ flagImage M φ t, ∀ y ∈ flagImage M φ t, dist x y ≤ m

def faceStar {n : ℕ+} {X : Type*} (M : ST1.PlanarMap n)
    (φ : ST1.FlagSphere M.val → X) (f : ST1.Face M.val) : Set X :=
  ⋃ (t : ST1.Flag n) (_ : (ST1.faceRotation M.val |> ST1.vertexGraph).connectedComponentMk
    (if t.2 then ST1.edgeFlip n t.1 else t.1) = f),
    flagImage M φ t

def primalEdgeImage {n : ℕ+} {X : Type*} (M : ST1.PlanarMap n)
    (φ : ST1.FlagSphere M.val → X) (e : ST1.Edge n) : Set X :=
  {x | ∃ (t : ST1.Flag n) (p : ST1.Triangle), t.1.1 = e ∧
    ST1.barycentric p 2 = 0 ∧ x = φ (ST1.flagInclusion M.val t p)}

def primalVertexImage {n : ℕ+} {X : Type*} (M : ST1.PlanarMap n)
    (φ : ST1.FlagSphere M.val → X) (d : ST1.Dart n) : X :=
  φ (ST1.flagInclusion M.val (d, false) (ST1.triangleCorner 0))

/-- Occurrence-sensitive directed edge list and its continuous drawing. Loops
are allowed, as are repeated darts. This is only a predicate on ST1 objects. -/
def DrawsPrimal {n : ℕ+} {X : Type*} [TopologicalSpace X] (M : ST1.PlanarMap n)
    (φ : ST1.FlagSphere M.val → X) (γ : C(unitInterval, X)) : Prop :=
  (∃ a : ST1.Dart n, ∀ s, γ s = primalVertexImage M φ a) ∨
  ∃ (L : ℕ) (d : Fin L → ST1.Dart n) (t : Fin (L + 1) → unitInterval),
    0 < L ∧ Monotone t ∧ t 0 = 0 ∧ t (Fin.last L) = 1 ∧
    (∃ a : ST1.Dart n, γ 0 = primalVertexImage M φ a) ∧
    (∀ i : Fin L, γ (t i.castSucc) = primalVertexImage M φ (d i) ∧
      γ (t i.succ) = primalVertexImage M φ (ST1.edgeFlip n (d i)) ∧
      γ '' Icc (t i.castSucc) (t i.succ) = primalEdgeImage M φ (d i).1) ∧
    (L = 0 → ∀ s, γ s = γ 0)

/-- A zero-edge example checks that the input reader need not hide existence or
probability theorems. It is not a surrogate FK model. -/
def constantPassage {O : Window} (x : O) : PassageData Unit O (fun _ => Unit) where
  available := fun _ _ _ => True
  draw := fun _ _ _ => ContinuousMap.const _ x
  edges := fun _ _ _ => 0
  vertex := fun _ _ _ _ => x
  part := fun _ _ _ _ => ()
  reverse := fun _ _ => ()
  denominator := fun _ => 1

theorem constantPassage_cost {O : Window} (x : O) (j : ℕ) :
    (constantPassage x).cost () j () = 0 := by simp [PassageData.cost, constantPassage]

theorem constantPassage_laws {O : Window} (x : O) : (constantPassage x).WalkLaws := by
  intro ω j w hw
  simp only [constantPassage, ContinuousMap.const_apply, true_and, and_true]
  intro a b hab hb
  have hb0 : b = 0 := Nat.eq_zero_of_le_zero hb
  have ha0 : a = 0 := Nat.eq_zero_of_le_zero (hab.trans hb)
  simp [ha0, hb0]

theorem constantPassage_ordered {O : Window} (x : O) : OrderedWalkLaws (constantPassage x) := by
  refine ⟨constantPassage_laws x, ?_⟩
  intro ω j w hw
  simp [constantPassage]

theorem recordCode_point {O : Window} (r : CertificateRecord O) :
    (recordCode r).1 = r.point := rfl

end CriticalFK.S17
