import CriticalFK.S10DefsLayers
import CriticalFK.ST3Loops

/-! Nested CLE4 through the Gaussian free field.
This is the standard description of CLE4 (Miller and Sheffield; Aru, Sepulveda, Werner,
arXiv 1603.03362, Section 4; Qian and Werner), and the one the paper uses on p. 88: "the two-valued
set at offsets (-2λ, 2λ) is the signed nonnested CLE4". The loops of a disk are the boundaries of
the components of the complement of the two-valued set with values -2λ, 2λ; inside each loop the
field minus its boundary value is an independent Dirichlet field, and one goes on there. The
names of `ST3CLE.lean` will be read from here; Brownian loop soups are not used any more. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.S43

/-- A bounded simply connected plane domain (the same words as `P25.BoundedDisk`). -/
def BoundedDisk (U : Window) : Prop :=
  (∃ f, IsUniformization f disc (onSphere U)) ∧ Bornology.IsBounded (points U)

/-- Domain and physical boundary height at a vertex of the nesting tree (last step first). -/
def nodeState (U : Window) (c : ℝ) (h : Fld U) : List ℕ → Window × ℝ
  | [] => (U, c)
  | n :: s =>
    let p := nodeState U c h s
    let A := S10.twoValued p.1 p.2 (2 * S10.heightGap) (2 * S10.heightGap)
      (restrictField p.1 h)
    (S10.cell p.1 A n, A.label n)

def nodeLayer (U : Window) (c : ℝ) (h : Fld U) (s : List ℕ) : S10.Layer :=
  let p := nodeState U c h s
  S10.twoValued p.1 p.2 (2 * S10.heightGap) (2 * S10.heightGap) (restrictField p.1 h)

/-- The vertices which exist: each step names a component by its own index. -/
def ActiveNode (U : Window) (c : ℝ) (h : Fld U) : List ℕ → Prop
  | [] => True
  | n :: s => ActiveNode U c h s ∧
    S10.CellIndex (nodeState U c h s).1 (nodeLayer U c h s) n

/-- `Γ` is the collection of ALL loops of all generations: one occurrence for each vertex except
the root, the simple loop along the boundary of its domain. The equivalence excludes missing
loops, additional loops and wrong multiplicities. -/
def IsNestedReadout (U : Window) (c : ℝ) (h : Fld U) (Γ : ST3.LoopCollection) : Prop :=
  ∃ e : {s : List ℕ // s ≠ [] ∧ ActiveNode U c h s} ≃ ST3.Occurrence Γ,
    ∀ s, (ST3.occurrenceLoop (e s)).IsSimple ∧
      (ST3.occurrenceLoop (e s)).trace = frontier (onSphere (nodeState U c h s.val).1)

/-- The law of the nested CLE4 of a bounded simply connected domain. -/
def IsNestedCLE4In (U : Set ST3.Sphere) (ν : ProbabilityMeasure ST3.LoopCollection) : Prop :=
  ∃ W : Window, BoundedDisk W ∧ onSphere W = U ∧
    ∃ F : Fld W → ST3.LoopCollection, AEMeasurable F (gffLaw W (fun _ => 0)) ∧
      (gffLaw W (fun _ => 0)).map F = (ν : Measure ST3.LoopCollection) ∧
      ∀ᵐ h ∂gffLaw W (fun _ => 0), IsNestedReadout W 0 h (F h) ∧ (F h).IsSimpleDisjoint

/-- The same set as `ST3.disk R` (by definition). -/
def disk (R : ℝ) : Set ST3.Sphere := OnePoint.some '' Metric.ball (0 : ℂ) R

/-- The Kemppainen--Werner law on the sphere: the limit of the nested laws of growing disks. -/
def IsWholePlaneNestedCLE4 (ν : ProbabilityMeasure ST3.LoopCollection) : Prop :=
  ∃ νR : ℕ → ProbabilityMeasure ST3.LoopCollection,
    (∀ n : ℕ, IsNestedCLE4In (disk ((n : ℝ) + 1)) (νR n)) ∧ Tendsto νR atTop (𝓝 ν)

/-- The layer with heights `c ± 2λ`. -/
def signedLayerLaw (U : Window) (c : ℝ) : Measure S10.Layer :=
  (gffLaw U (fun _ => c)).map (S10.twoValued U c (2 * S10.heightGap) (2 * S10.heightGap))

/-- Given the closed set, the signs of the labels are independent and fair (the same words as
`S10.IndependentFairLabels`). -/
def FairLabels (U : Window) (c : ℝ) : Prop :=
  ∀ (n : ℕ) (i : Fin n → ℕ), Function.Injective i →
    ∀ B : Set S10.Layer, MeasurableSet B →
      (∀ A A', A.trace = A'.trace → (A ∈ B ↔ A' ∈ B)) →
      (∀ A ∈ B, ∀ k, S10.CellIndex U A (i k)) → ∀ ε : Fin n → Bool,
    signedLayerLaw U c {A | A ∈ B ∧
        ∀ k, A.label (i k) = c + (if ε k then 2 else -2) * S10.heightGap} =
      (1 / 2 : ℝ≥0∞) ^ n * signedLayerLaw U c B

/-- The boundaries of the cells are disjoint simple loops which form a locally finite collection. -/
def LayerIsLoops (U : Window) (c : ℝ) : Prop :=
  ∀ᵐ A ∂signedLayerLaw U c, ∃ Γ : ST3.LoopCollection, Γ.IsSimpleDisjoint ∧
    ∃ e : {n : ℕ // S10.CellIndex U A n} ≃ ST3.Occurrence Γ,
      ∀ n, (ST3.occurrenceLoop (e n)).IsSimple ∧
        (ST3.occurrenceLoop (e n)).trace = frontier (onSphere (S10.cell U A n))

example (U : Window) (c : ℝ) (h : Fld U) : ActiveNode U c h [] := trivial
example (U : Window) (c : ℝ) (h : Fld U) : nodeState U c h [] = (U, c) := rfl

end CriticalFK.S43
