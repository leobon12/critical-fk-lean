import CriticalFK.I01DefsMosaics

/-! Actual retention readers on the common primary space. Finite and limiting
regions are kept distinct: a finite cell can cross two disjoint buffers at
small perimeter. Limit cells are upper limits in the common placed sphere. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.I01

def mosaicPieceAt (x : PalmSample) (P : ℝ) (h : ℕ) (m : MosaicMarks) (i : ℕ) :=
  (finiteMosaicPieces x P h m)[i]?

def retainedCell {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω)
    (j : ℕ) (ω : Ω) (h : ℕ) (m : MosaicMarks) (i : ℕ) : Set ST1.Sphere :=
  (mosaicPieceAt (p.finite j ω) (p.scale j) h m i).map
    (fun a => p.placement ω j '' a.cell) |>.getD ∅

def retainedStar {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω)
    (j : ℕ) (ω : Ω) (h : ℕ) (m : MosaicMarks) (i : ℕ) : Set ST1.Sphere :=
  (mosaicPieceAt (p.finite j ω) (p.scale j) h m i).map
    (fun a => p.placement ω j '' a.star) |>.getD ∅

/-- A triangle has two flags. Boundary edges and point disks have zero area;
the S03 triangle unit is retained, independently of the total sampled size. -/
def MosaicPiece.area {x : PalmSample} (P : ℝ) (a : MosaicPiece x) : ℝ≥0∞ :=
  let M := ST1.representative x.2.1.1.1
  let flags := Finset.univ.filter (fun t : ST1.Flag (ST4.size x.1) =>
    Set.range (ST1.flagInclusion M.1.val t) ⊆ a.cell)
  ENNReal.ofReal (pairAreaUnit P * flags.card / 2)

def retainedArea {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω)
    (j : ℕ) (ω : Ω) (h : ℕ) (m : MosaicMarks) (i : ℕ) : ℝ≥0∞ :=
  (mosaicPieceAt (p.finite j ω) (p.scale j) h m i).map
    (MosaicPiece.area (p.scale j)) |>.getD 0

def retainedPerimeter {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω)
    (j : ℕ) (ω : Ω) (h : ℕ) (m : MosaicMarks) (i : ℕ) : ℝ :=
  (((mosaicPieceAt (p.finite j ω) (p.scale j) h m i).bind (·.after)).map
    (fun z => (z.disk.filling.1:ℝ) / p.scale j)).getD 0

def retainedTerminal (h i : ℕ) : Bool :=
  match (mosaicRequests h)[i]? with
  | some (.terminal _ _) => true
  | _ => false

def patchAssignment {B : ℕ} (b : S12.PrivateBuffers B ST1.Sphere)
    (K : Set ST1.Sphere) : Option (Fin B) :=
  (List.finRange B).find? (fun j => (K ∩ b.protection j).Nonempty)

def finiteRetention {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω)
    {B : ℕ} (b : S12.PrivateBuffers B ST1.Sphere)
    (j : ℕ) (ω : Ω) (h : ℕ) (m : MosaicMarks) : S12.Retention B ST1.Sphere where
  pieces := retainedCell p j ω h m
  star := retainedStar p j ω h m
  assignment i := patchAssignment b (retainedCell p j ω h m i ∪ retainedStar p j ω h m i)
  area := retainedArea p j ω h m
  perimeter := retainedPerimeter p j ω h m
  terminal := retainedTerminal h

/-- The physical region assigned to a protected patch. -/
def retentionRegion {B : ℕ} (r : S12.Retention B ST1.Sphere) (b : Fin B) :
    Set ST1.Sphere :=
  ⋃ i : ℕ, ⋃ (_ : r.assignment i = some b), r.pieces i ∪ r.star i

/-- Completeness alone permits an empty list. Coverage retains every whole
flag meeting a protected set, including every boundary and vertex lift. -/
def finiteProtectionCovered {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω)
    {B : ℕ} (b : S12.PrivateBuffers B ST1.Sphere)
    (j : ℕ) (ω : Ω) (h : ℕ) (m : MosaicMarks) : Prop :=
  let z := p.finite j ω
  let M := ST1.representative z.2.1.1.1
  ∀ a : Fin B, ∀ t : ST1.Flag (ST4.size z.1),
    let F := Set.range (fun q => p.placement ω j (ST1.flagInclusion M.1.val t q))
    (F ∩ b.protection a).Nonempty → F ⊆ retentionRegion (finiteRetention p b j ω h m) a

/-- Geometrically available reserve region. Conditional freshness after its
selection is a separate reservoir statement; this complement does not assert it. -/
def reserveRegion {B : ℕ} (b : S12.PrivateBuffers B ST1.Sphere) : Set ST1.Sphere :=
  (⋃ j, b.protection j)ᶜ

def finiteRetentionExperiment {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω)
    {B : ℕ} (b : S12.PrivateBuffers B ST1.Sphere) (j : ℕ) :
    S12.RetentionExperiment Ω MosaicMarks ST1.Sphere B where
  law := p.law
  marks _ _ := mosaicMarkLaw
  chart ω h m := finiteMosaic (p.finite j ω) (p.scale j) h m
  retention ω h m := finiteRetention p b j ω h m
  admissible ω h := {m | finiteMosaicAdmissible (p.finite j ω) (p.scale j) h m}
  unobserved _ := reserveRegion b

def spatialUpperLimit (A : ℕ → Set ST1.Sphere) : Set ST1.Sphere :=
  ⋂ k : ℕ, closure (⋃ j ≥ k, A j)

def limitRetention {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω)
    {B : ℕ} (b : S12.PrivateBuffers B ST1.Sphere)
    (ω : Ω) (h : ℕ) (m : MosaicMarks) : S12.Retention B ST1.Sphere where
  pieces i := spatialUpperLimit (fun j => retainedCell p j ω h m i)
  star i := spatialUpperLimit (fun j => retainedStar p j ω h m i)
  assignment i := patchAssignment b
    (spatialUpperLimit (fun j => retainedCell p j ω h m i) ∪
      spatialUpperLimit (fun j => retainedStar p j ω h m i))
  area i := liminf (fun j => retainedArea p j ω h m i) atTop
  perimeter i := liminf (fun j => retainedPerimeter p j ω h m i) atTop
  terminal := retainedTerminal h

def eventuallyAdmissible {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω)
    (ω : Ω) (h : ℕ) (m : MosaicMarks) : Prop :=
  ∀ᶠ j in atTop, finiteMosaicAdmissible (p.finite j ω) (p.scale j) h m

/-- Both directions, including the empty-set convention. -/
def SpatialSetLimit (A : ℕ → Set ST1.Sphere) (K : Set ST1.Sphere) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop,
    (∀ x ∈ A j, ∃ y ∈ K, dist x y < ε) ∧
    (∀ y ∈ K, ∃ x ∈ A j, dist x y < ε)

/-- Early marked-chart extraction obligation. It is charged to the same
common existence theorem, through U7.5a, L7.2, P5.16--P5.18 and the flag mesh.
No independence, affine identity, density, or metric estimate is included. -/
def HasMosaicLimits {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) : Prop :=
  ∀ h, ∀ᵐ ω ∂p.law, ∀ᵐ m ∂mosaicMarkLaw,
    eventuallyAdmissible p ω h m → ∀ i < (mosaicRequests h).length,
      SpatialSetLimit (fun j => retainedCell p j ω h m i)
        (spatialUpperLimit (fun j => retainedCell p j ω h m i)) ∧
      SpatialSetLimit (fun j => retainedStar p j ω h m i)
        (spatialUpperLimit (fun j => retainedCell p j ω h m i)) ∧
      Tendsto (fun j => retainedArea p j ω h m i) atTop
        (𝓝 (liminf (fun j => retainedArea p j ω h m i) atTop)) ∧
      Tendsto (fun j => retainedPerimeter p j ω h m i) atTop
        (𝓝 (liminf (fun j => retainedPerimeter p j ω h m i) atTop))

def IsMarkedPrimaryExtraction {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) : Prop :=
  IsPrimaryExtraction p ∧ HasMosaicLimits p

theorem finiteRetentionExperiment_law {Ω : Type} [MeasurableSpace Ω]
    (p : PrimaryData Ω) {B : ℕ} (b : S12.PrivateBuffers B ST1.Sphere) (j : ℕ) :
    (finiteRetentionExperiment p b j).law = p.law := rfl

end CriticalFK.I01
