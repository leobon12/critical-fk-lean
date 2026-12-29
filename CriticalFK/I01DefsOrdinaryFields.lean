import CriticalFK.I01DefsOrdinaryBasis
import CriticalFK.I01DefsFieldCompanion
import CriticalFK.I01DefsFieldKernels
import CriticalFK.S15DefsFields

/-! The ordinary field extension samples the fixed S10 conditional kernel.
The original finite maps, directions, offsets, height and observations are
pulled back from the first coordinate. Protected payloads retain both fields
and every supported lower/upper profile in the base denominator units. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.I01

abbrev OrdinaryFieldSample (Ω : Type) := Ω × S10.WallSample

def ordinaryFieldTarget {Ω : Type} [MeasurableSpace Ω]
    (x : OrdinaryData Ω) (ω : Ω) : ST2.State × ST3.LoopCollection :=
  (x.state ω, ST3.mapCollection
    (S16.prescribedNormalization (x.limit ω).1.2) (x.limit ω).1.1.2)

/-- The first mark lies on the blue side of the central loop. The marked loop of a finite map is read from its blue
side (`finiteMarked`, `marked`: bit `false`), and `S09.MarkedComparison` sends the blue filling to `sideDomain` of the limit
bit. So this event of the limit is the limit of the event "the first mark is blue" of the finite maps, at every offset. -/
def markBlue (s : S09.SphereMarked) : Prop := s.1.2 0 ∈ S08.sideDomain s.2.1 s.2.2

/-- The convention of p.142 in the walls: the side of the wall L which contains p has mean 0 modulo 4. -/
def wallBlue (L : ST3.Loop) (p : ST1.Sphere) (w : S10.WallSample) : Prop :=
  ∃ n, (w.2 n).isSome = true ∧ (S10.selectedWall w.2 n).loop = L ∧
    ∃ s : Side, p ∈ (S10.selectedWall w.2 n).side s ∧ ∃ k : ℤ, (S10.selectedWall w.2 n).datum s = 4 * k * S10.heightGap

/-- Half of the period added to the field and to all levels. This keeps the law of the pair (field, walls). -/
def flipSample (w : S10.WallSample) : S10.WallSample :=
  (w.1.raise (2 * S10.heightGap),fun n => if (w.2 n).isSome = true then
    some ⟨(S10.selectedWall w.2 n).loop,(S10.selectedWall w.2 n).leftPoint,((S10.selectedWall w.2 n).level + 2) % 4⟩ else none)

/-- The sample with the colours of the map, seen through the chart f: "a blue-side field mean is 0 modulo 4 in
height-gap units" (p.142). One loop is enough: colours and even heights both alternate. The same rule serves the maps of
random size (`colouredSample`) and the ordinary maps (`ordinaryFieldLaw`). -/
def paintSample (f : ST1.Sphere ≃ₜ ST1.Sphere) (s : S09.SphereMarked) (w : S10.WallSample) : S10.WallSample :=
  if wallBlue (s.2.1.map f) (f (s.1.2 0)) w ↔ markBlue s then w else flipSample w

/-- The auxiliary field drawn given state and loops alone; its colours are not yet those of the map. -/
def plainOrdinaryFieldLaw {Ω : Type} [MeasurableSpace Ω]
    (x : OrdinaryData Ω) : Measure (OrdinaryFieldSample Ω) :=
  x.law.bind (fun ω => (fieldCompanionKernel (ordinaryFieldTarget x ω)).map
    (fun w => (ω,w)))

/-- The auxiliary field is drawn given state and loops and gets the colours of the map. -/
def ordinaryFieldLaw {Ω : Type} [MeasurableSpace Ω]
    (x : OrdinaryData Ω) : Measure (OrdinaryFieldSample Ω) :=
  (plainOrdinaryFieldLaw x).map fun s =>
    (s.1,paintSample (S16.prescribedNormalization (x.limit s.1).1.2) (x.limit s.1) s.2)

def ordinaryFieldExtension {Ω : Type} [MeasurableSpace Ω]
    (x : OrdinaryData Ω) : OrdinaryData (OrdinaryFieldSample Ω) where
  law := ordinaryFieldLaw x
  index := x.index
  unit := x.unit
  finite i j ω := x.finite i j ω.1
  limit ω := x.limit ω.1
  height ω := x.height ω.1

def ordinaryFields {Ω : Type} [MeasurableSpace Ω]
    (x : OrdinaryData Ω) (ω : OrdinaryFieldSample Ω) :
    PlaneField × S10.AuxiliaryField := (x.field ω.1,ω.2.1)

/-- Coordinates outside the protected region are padded by the existing
empty test. This keeps the full countable vector without retaining any
observation that straddles the region's boundary. -/
def regionCoordinate (V : Set ℂ) (q : ℕ) : ℕ :=
  if testFootprint q ⊆ V then q else emptyTestIndex

def regionProfiles {Ω : Type} [MeasurableSpace Ω] (x : OrdinaryData Ω)
    (ξ : ℝ) (V : Set ℂ) (ω : Ω) : ℤ → PassageProfiles :=
  fun i => ((fun q => (ordinaryProfiles x ξ i ω).1 (regionCoordinate V q)),
    fun q => (ordinaryProfiles x ξ i ω).2 (regionCoordinate V q))

abbrev RetainedOrdinary (U : Window) := S15.LocalPair U × PassageProfiles

def retainedOrdinary {Ω : Type} [MeasurableSpace Ω] (x : OrdinaryData Ω)
    (ξ : ℝ) (U : Window) (s : S15.Shell) (ω : OrdinaryFieldSample Ω) :
    RetainedOrdinary U :=
  (S15.zoomPair U s.center s.radius 0 (x.field ω.1) ω.2.1,
    regionProfiles x ξ ((fun z : ℂ => s.center + s.radius * z) '' (U : Set ℂ)) ω.1 0)

def innerWindow (g : S15.ShellGeometry) : Window :=
  ⟨Metric.ball (0 : ℂ) (g.inner - g.clearance),Metric.isOpen_ball⟩

def exteriorWindow (g : S15.ShellGeometry) : Window :=
  ⟨(Metric.closedBall (0 : ℂ) g.enlargement)ᶜ,Metric.isClosed_closedBall.isOpen_compl⟩

def ordinaryInner {Ω : Type} [MeasurableSpace Ω] (x : OrdinaryData Ω)
    (ξ : ℝ) (g : S15.ShellGeometry) := retainedOrdinary x ξ (innerWindow g)

def ordinaryExterior {Ω : Type} [MeasurableSpace Ω] (x : OrdinaryData Ω)
    (ξ : ℝ) (g : S15.ShellGeometry) := retainedOrdinary x ξ (exteriorWindow g)

theorem ordinaryFieldExtension_observations {Ω : Type} [MeasurableSpace Ω]
    (x : OrdinaryData Ω) (ξ : ℝ) (i : ℤ) (ω : OrdinaryFieldSample Ω) :
    (ordinaryFieldExtension x).observations ξ i ω = x.observations ξ i ω.1 := rfl

theorem regionCoordinate_exact (V : Set ℂ) (q : ℕ)
    (h : testFootprint q ⊆ V) : regionCoordinate V q = q := by
  simp [regionCoordinate,h]

end CriticalFK.I01
