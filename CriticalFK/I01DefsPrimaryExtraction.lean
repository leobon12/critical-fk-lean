import CriticalFK.I01DefsPrimaryLimit
import CriticalFK.I01DefsRingPanels
import CriticalFK.S12StatementsPrimaryRepair

/-! The early all-target part of the extraction contract. These clauses are
obligations of the common-extraction existence theorem. They come from the
compatible-route, mesh and volume results of Sections 5–6; no metric or
conformal identification is included. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.I01

def finitePrimaryCell {Ω : Type} [MeasurableSpace Ω] (x : PrimaryData Ω)
    (ω : Ω) (j : ℕ) (a : S12.Address) : Set ST1.Sphere :=
  match finiteCaller (x.finite j ω) a with
  | none => ∅
  | some c => x.placement ω j '' c.disk.cell

/-- Joint occurrence/volume realization, including every whole child cell, in one
placement whose flags become small everywhere. The flags are needed for the stars of the
retained pieces (H11, 7); the raw extraction has this clause in `SpatialComparison`, and
`S48.PairPlacement` gives it. -/
def PrimaryCellComparison {Ω : Type} [MeasurableSpace Ω]
    (x : PrimaryData Ω) : Prop :=
  ∀ᵐ ω ∂x.law, (∀ a ε, 0 < ε → ∀ᶠ j in atTop,
    ∀ z ∈ finitePrimaryCell x ω j a,
      ∃ w ∈ (x.limit ω).cell a, dist z w < ε) ∧
    S09.placedFlagMesh (fun j => ⟨ST4.size (x.finite j ω).1,(x.finite j ω).2.1.1⟩) (x.placement ω)

def finitePrimarySource (z : PalmSample) (a : S12.Address) : ℝ :=
  sourceSeed z.2.1.2 ((finiteCaller z a).map (fun c => c.disk.key) |>.getD (2 :: a))

def finitePrimaryTarget (z : PalmSample) (a : S12.Address) (i : ℕ) : ℝ :=
  targetSeed z.2.1.2 ((finiteCaller z a).map (·.poolKey) |>.getD (2 :: a)) i

/-- Sources, target lists and whole nodes of the finite trees converge for almost every
sample. The joint cylinder clause below speaks about laws only, and "the finite chart is
constant from some size on" needs the nodes at the same sample. The coupling gives it
(`S48.PairPlacement`: length, area, birth, direction, labels, path up to a late time).
The clause on `v` prevents two unrelated source arrays: owner D7.1 does not itself equate
the node's stored source with its source reader. -/
def PrimaryLabels {Ω : Type} [MeasurableSpace Ω] (x : PrimaryData Ω) : Prop :=
  ∀ᵐ ω ∂x.law, ∀ a,
    Tendsto (fun j => finitePrimarySource (x.finite j ω) a) atTop
      (𝓝 ((x.limit ω).sources (Encodable.encode a))) ∧
    (∀ i, Tendsto (fun j => finitePrimaryTarget (x.finite j ω) a i) atTop
      (𝓝 ((x.limit ω).targets a i))) ∧
    (∀ v, (x.limit ω).tree a = .inr v →
      v.1 = Encodable.encode a ∧
      ((x.limit ω).fresh a → 0 < (x.limit ω).perimeter a →
        v.2.2.2.1 = (x.limit ω).sources (Encodable.encode a))) ∧
    Tendsto (fun j => finitePrimary (x.finite j ω) (x.scale j) (pairAreaUnit (x.scale j)) a)
      atTop (𝓝 ((x.limit ω).tree a))

/-- Pairwise smallness; true for the empty set, no junk diameters. -/
def Small (ε : ℝ) (S : Set ST1.Sphere) : Prop := ∀ x ∈ S, ∀ y ∈ S, dist x y < ε

/-- The part which the steps `l ≤ i < r` of the caller `a` take off its disk. The same
set as `MosaicPiece.cell` of a sweep. -/
def exploredCell (x : PalmSample) (a : S12.Address) (l r : ℕ) :
    Set (ST1.FlagSphere (ST1.representative x.2.1.1.1).1.val) :=
  {q | ∃ i e, l ≤ i ∧ i < r ∧ (requestTrace x a)[i]? = some e ∧
    (q ∈ e.child.cell ∨ ∃ z, requestState x a i = some z ∧ q ∈ exposedOperation x.2.1 z e)}

/-- The size which `jumpIndices` compares with the cutoff. -/
def stepSize : F14.Step → ℕ
  | .bridge _ j => j
  | .face _ runs => max runs.length runs.sum

/-- Finite spatial modulus for sweeps. A short run of steps without a large jump takes off a small set. -/
def SweepMesh {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) (ω : Ω) : Prop :=
  ∀ (a : S12.Address) (ε : ℝ), 0 < ε → ∃ s : ℝ, 0 < s ∧ ∀ᶠ j in atTop, ∀ l r : ℕ,
    (r : ℝ) - l ≤ s * F05.peelingTime (p.scale j) →
    (∀ i e, l ≤ i → i < r → (requestTrace (p.finite j ω) a)[i]? = some e →
      (stepSize e.step : ℝ) ≤ s * p.scale j) →
    Small ε (p.placement ω j '' exploredCell (p.finite j ω) a l r)

/-- Finite terminal modulus. The lifetime of the limit node is finite, and the survivor
shrinks to the target before it. -/
def EndMesh {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) (ω : Ω) : Prop :=
  ∀ (a : S12.Address) (ε : ℝ), 0 < ε → ∀ v, (p.limit ω).tree a = .inr v →
    v.2.2.2.2.1 ≠ ⊤ ∧ ∃ t : ℝ, 0 < t ∧ ENNReal.ofReal t < v.2.2.2.2.1 ∧ ∀ᶠ j in atTop, ∀ (l : ℕ) z,
      t * F05.peelingTime (p.scale j) ≤ l → requestState (p.finite j ω) a l = some z →
      Small ε (p.placement ω j '' z.disk.cell)

/-- Finite ring modulus. Short slices of the central ring and of every exposed ring are
small. The bound counts outer bases in the unit of perimeter. -/
def RingMesh {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) (ω : Ω) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    (∃ s : ℝ, 0 < s ∧ ∀ᶠ j in atTop, ∀ lo hi : ℕ, (hi : ℝ) - lo ≤ s * p.scale j →
      Small ε (p.placement ω j '' (centralPanel (p.finite j ω)).slice lo hi)) ∧
    ∀ a : S12.Address, ∃ s : ℝ, 0 < s ∧ ∀ᶠ j in atTop, ∀ (l : ℕ) z e,
      requestState (p.finite j ω) a l = some z → (requestTrace (p.finite j ω) a)[l]? = some e →
      ∀ lo hi : ℕ, (hi : ℝ) - lo ≤ s * p.scale j →
        Small ε (p.placement ω j '' (facePanel (p.finite j ω).2.1 z e).slice lo hi)

/-- Uniform ring balance. Outer and inner length of every ring of a caller agree in the unit of
perimeter. The path reads the outer length only, `jumpIndices` reads both. -/
def RingBalance {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) (ω : Ω) : Prop :=
  ∀ (a : S12.Address) (ε : ℝ), 0 < ε → ∀ᶠ j in atTop,
    ∀ e ∈ requestTrace (p.finite j ω) a, ∀ side runs, e.step = .face side runs →
      |(runs.length : ℝ) - runs.sum| < ε * p.scale j

/-- Uniform balance of ring slices (P1311): outer and inner number of bases of every slice of the central ring and of every
ring of a caller agree in the unit of perimeter. `RingBalance` is the case of the whole ring of a caller. -/
def SliceBalance {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) (ω : Ω) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    (∀ᶠ j in atTop, ∀ lo hi : ℕ, lo ≤ hi → hi ≤ palmBlue (p.finite j ω) →
      |((((List.finRange (centralPanel (p.finite j ω)).length).filter fun i =>
          lo ≤ (centralPanel (p.finite j ω)).baseIndex i ∧
            (centralPanel (p.finite j ω)).baseIndex i < hi).length : ℕ) : ℝ) - 2 * ((hi : ℝ) - lo)|
        < ε * p.scale j) ∧
    ∀ a : S12.Address, ∀ᶠ j in atTop, ∀ e ∈ requestTrace (p.finite j ω) a, ∀ side runs,
      e.step = .face side runs → ∀ lo hi : ℕ, lo ≤ hi → hi ≤ runs.length →
        |((((runs.drop lo).take (hi - lo)).sum : ℕ) : ℝ) - ((hi : ℝ) - lo)| < ε * p.scale j

/-- Finite exploration moduli supplied by spatial observation comparison along the coupling subsequence. -/
def ExplorationMesh {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) : Prop :=
  ∀ᵐ ω ∂p.law, SweepMesh p ω ∧ EndMesh p ω ∧ RingMesh p ω ∧ RingBalance p ω ∧ SliceBalance p ω

/-- Every nonempty open set contains the whole closed cell of an address, with
positive perimeter and positive finite area. -/
def PrimaryCellsFill {Ω : Type} [MeasurableSpace Ω] (x : PrimaryData Ω) : Prop :=
  ∀ᵐ ω ∂x.law, ∀ U : Set ST1.Sphere, IsOpen U → U.Nonempty →
    ∃ a, (∃ v, (x.limit ω).tree a = .inr v) ∧ closure ((x.limit ω).cell a) ⊆ U ∧
      0 < (x.limit ω).perimeter a ∧ 0 < (x.limit ω).area a ∧ (x.limit ω).area a < ⊤

/-- The step which detaches a fixed child of the limit tree is found by fixed
requests in both scale units and central-blue perimeter units, from some size on.
The latter gives the chronological mosaic selector without a further rank-transfer
hypothesis. A positive gap from the scale cutoff makes the cut list stable, and
the selected jump occurs before a fixed time strictly below the limiting lifetime.
These are the finite forms of avoiding limit jump sizes and excluding the final
survivor. Address `[0]` is the red root, not a child. -/
def PrimaryRequests {Ω : Type} [MeasurableSpace Ω] (x : PrimaryData Ω) : Prop :=
  ∀ᵐ ω ∂x.law, ∀ (a : S12.Address) (i : ℕ), a ++ [i] ≠ [0] →
    (∃ v, (x.limit ω).tree (a ++ [i]) = .inr v) →
    ∃ (face : Bool) (ε ε' : ℚ) (rank rank' : ℕ) (t η : ℝ), 0 < ε ∧ 0 < ε' ∧ 0 < η ∧
      (∀ v, (x.limit ω).tree a = .inr v → ENNReal.ofReal t < v.2.2.2.2.1) ∧ ∀ᶠ j in atTop,
      (∀ e ∈ requestTrace (x.finite j ω) a,
        η * x.scale j ≤ |(stepSize e.step : ℝ) - ε * x.scale j|) ∧
      ∃ s e c, requestJump (x.finite j ω) a (x.scale j) ε face rank = some (s, e) ∧
        requestJump (x.finite j ω) a (palmBlue (x.finite j ω)) ε' face rank' = some (s, e) ∧
        0 < s ∧ (s : ℝ) ≤ t * F05.peelingTime (x.scale j) ∧
        finiteCaller (x.finite j ω) a = some c ∧
        finiteCaller (x.finite j ω) (a ++ [i]) =
          some (detachedCaller (x.finite j ω).2.1 c e)

/-- Primitive spatial observations are Cauchy in the common placement, at almost every
neutral mark for eventually valid raw requests. This retains the convergence part of S09.ObservationComparison, in
addition to the moduli above. No chart, protection, cost, or limiting mosaic is used.
The two directions include the empty-set convention; flag mesh then handles stars. -/
def PrimaryObservationCauchy {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) : Prop :=
  ∀ h, ∀ᵐ ω ∂p.law, ∀ᵐ m ∂mosaicMarkLaw,
    (∀ᶠ j in atTop, ∀ q ∈ finiteMosaicPieces (p.finite j ω) (p.scale j) h m,
      q.Valid (p.scale j) (mosaicRequests h) m) →
    ∀ i < (mosaicRequests h).length, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ j ≥ N, ∀ k ≥ N,
      let A := (((finiteMosaicPieces (p.finite j ω) (p.scale j) h m)[i]?).map
        (fun q => p.placement ω j '' q.cell)).getD ∅
      let B := (((finiteMosaicPieces (p.finite k ω) (p.scale k) h m)[i]?).map
        (fun q => p.placement ω k '' q.cell)).getD ∅
      (∀ z ∈ A, ∃ w ∈ B, dist z w < ε) ∧ (∀ w ∈ B, ∃ z ∈ A, dist z w < ε)

/-- Explicit early obligations. `D7_1` here specifies the actual stopped
source law and the common primary marginal; `L7_2` specifies its preterminal
countable realization. These are charged to existence, not silently supplied
as theorem fields. The finite tree and its units are fixed by the adapter. -/
def IsPrimaryExtraction {Ω : Type} [MeasurableSpace Ω]
    (x : PrimaryData Ω) : Prop :=
  Tendsto x.scale atTop atTop ∧
  (∀ j, 0 < x.scale j ∧ Measurable (x.finite j) ∧
    x.law.map (x.finite j) = pairLaw (x.scale j)) ∧
  S12.D7_1 (primaryExperiment x) ∧
  S12.L7_2_encoding_repaired (primaryExperiment x) ∧
  S12.L7_2_mesh_exact (primaryExperiment x) ∧
  S12.L7_2_joint_repaired (primaryExperiment x) ∧ PrimaryCellComparison x ∧ PrimaryLabels x ∧
  ExplorationMesh x ∧ PrimaryCellsFill x ∧ PrimaryRequests x ∧ PrimaryObservationCauchy x

end CriticalFK.I01
