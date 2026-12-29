import CriticalFK.P594Limit
import CriticalFK.P1159Stable
import CriticalFK.P1374Window
import CriticalFK.P1483

/-! P1159: vocabulary for the limits of the holes. The limit tree is good (no jump of the size of a cutoff, no two
jumps of the same size); a sequence of finite samples converges to a tree; a sweep owns the disk at an address. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1159
open I01 S08 P1153

/-- A good limit tree: all nodes exist with positive perimeter and area and finite lifetime, and the path is zero from
the lifetime on; no jump has the size of a rational cutoff, in the unit 1 or in the unit of the root; two jumps of one
path have different sizes. -/
structure TreeGood (t : S12.PrimaryInput) : Prop where
  node : ∀ a, ∃ v, t a = .inr v ∧ life v ≠ ⊤ ∧ 0 < tot (path v) 0 ∧ 0 < P594.nodeArea (t a)
  stop : ∀ a v, t a = .inr v → ∀ s : ℝ≥0, life v ≤ s → path v s = 0
  free : ∀ a v, t a = .inr v → ∀ κ : ℚ, 0 < κ → ∀ τ,
    |G (path v) τ| ≠ κ ∧ |G (path v) τ| ≠ κ * P594.perimOf (t [])
  ties : ∀ a v, t a = .inr v → ∀ σ τ, G (path v) σ ≠ 0 → |G (path v) σ| = |G (path v) τ| → σ = τ

/-- The ring balance of one sample up to ε, for one caller. -/
def Balanced (x : PalmSample) (P : ℝ) (a : S12.Address) (ε : ℝ) : Prop :=
  ∀ e ∈ requestTrace x a, ∀ side runs, e.step = .face side runs → |(runs.length : ℝ) - runs.sum| < ε * P

abbrev Placement (x : PalmSample) := ST1.FlagSphere (ST1.representative x.2.1.1.1).1.val ≃ₜ ST1.Sphere

/-- The finite samples x j at the scales P j converge to the tree t. -/
structure Seq (P : ℕ → ℝ) (x : ℕ → PalmSample) (t : S12.PrimaryInput) : Prop where
  scale : Tendsto P atTop atTop
  node : ∀ a, Tendsto (fun j => finitePrimary (x j) (P j) (pairAreaUnit (P j)) a) atTop (𝓝 (t a))
  ring : ∀ a ε, 0 < ε → ∀ᶠ j in atTop, Balanced (x j) (P j) a ε

/-- A limit with the given tree; the other fields are not used. -/
def limitOf (t : S12.PrimaryInput) : PrimaryLimit where
  tree := t
  route _ _ _ := stepWordPath 0 []
  cell _ := ∅
  inherited _ := none
  ordinary _ := ∅
  targets _ _ := 0
  sources _ := 0
  read _ := 0

/-- The sequence as an extraction with one point. -/
def seqData (P : ℕ → ℝ) (x : ℕ → PalmSample) (t : S12.PrimaryInput) (H : ∀ j, Placement (x j)) : PrimaryData Unit :=
  ⟨Measure.dirac (), P, fun j _ => x j, fun _ => limitOf t, fun _ j => H j⟩

/-- No mark is a jump time of the tree. -/
def Quiet (t : S12.PrimaryInput) (u : Seeds) : Prop :=
  ∀ a v, t a = .inr v → ∀ (lo hi : ℚ) (k : ℕ), 0 ≤ (lo : ℝ) → lo < hi →
    G (path v) (mosaicTime (u, []) (.mark lo hi k)).toNNReal = 0

/-- The disk at address l is, or lies in, a disk which a step of the sweep number i cuts off. -/
def Owned (c : FiniteChartCode) (P : ℝ) (l : S12.Address) (i : ℕ) (w : PalmSample × MosaicMarks) : Prop :=
  ∃ d p, finiteCaller w.1 l = some d ∧ (finiteMosaicPieces w.1 P c.key.requests w.2)[i]? = some p ∧
    p.request.isSweep = true ∧ ∃ e ∈ p.events, Set.range d.disk.dart ⊆ Set.range e.child.dart

/-! The statements. -/

/-- The limit trees of the maps of random size are good. -/
def FreeTree : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω), IsRawChartExtraction x →
    ∀ᵐ ω ∂x.primary.law, TreeGood (x.primary.limit ω).tree

/-- The limit trees of the maps with exactly n edges are good. -/
def UnitTree : Prop :=
  ∀ (n : ℕ → ℕ) (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω), IsUnitChartExtraction n x →
    ∀ᵐ ω ∂x.primary.law, TreeGood (x.primary.limit ω).tree

/-- Every node has a fixed step: the hypotheses of the lemmas of P1374 and P1483. -/
def SeqBase : Prop :=
  ∀ (P : ℕ → ℝ) (x : ℕ → PalmSample) (t : S12.PrimaryInput) (H : ∀ j, Placement (x j)), TreeGood t → Seq P x t →
    P1374.Base (seqData P x t H) () ∧ P1483.Full (seqData P x t H) ()

/-- Holes are decided by the sweeps which own the disk. -/
def HoleSweeps : Prop :=
  ∀ c : FiniteChartCode, c.Separable → P594.NoOverlap c → ∀ (l : S12.Address) (P : ℕ → ℝ) (x : ℕ → PalmSample)
    (t : S12.PrimaryInput) (H : ∀ j, Placement (x j)) (m : ℕ → MosaicMarks), TreeGood t → Seq P x t →
    P1374.Base (seqData P x t H) () → P1483.Full (seqData P x t H) () → (∀ j, c.Realized (x j) (P j) (m j)) →
    (∀ i, Settles fun j => Owned c (P j) l i (x j, m j)) → Settles fun j => P594.IsHole c (P j) l (x j, m j)

/-- Convergent marks decide which sweep owns the disk. -/
def MarksOwn : Prop :=
  ∀ c : FiniteChartCode, c.Separable → ∀ (l : S12.Address) (P : ℕ → ℝ) (x : ℕ → PalmSample)
    (t : S12.PrimaryInput) (H : ∀ j, Placement (x j)) (m : ℕ → MosaicMarks), TreeGood t → Seq P x t →
    P1374.Base (seqData P x t H) () → P1483.Full (seqData P x t H) () → (∀ j, c.Realized (x j) (P j) (m j)) →
    ∀ (u : Seeds) (s : List ℕ), (∀ j, (m j).2 = s) → Tendsto (fun j => (m j).1) atTop (𝓝 u) → Quiet t u →
      ∀ i, Settles fun j => Owned c (P j) l i (x j, m j)

/-- Convergent axes decide which sweep owns the disk, for any marks. -/
def AxesOwn : Prop :=
  ∀ c : FiniteChartCode, c.Separable → ∀ (l : S12.Address) (P : ℕ → ℝ) (x : ℕ → PalmSample)
    (t : S12.PrimaryInput) (H : ∀ j, Placement (x j)) (m : ℕ → MosaicMarks), TreeGood t → Seq P x t →
    P1374.Base (seqData P x t H) () → P1483.Full (seqData P x t H) () → (∀ j, c.Realized (x j) (P j) (m j)) →
    ∀ w : ChartScales, Tendsto (fun j => finiteScales c (x j) (P j) (m j)) atTop (𝓝 w) →
      ∀ i, Settles fun j => Owned c (P j) l i (x j, m j)

end CriticalFK.P1159
