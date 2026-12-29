import CriticalFK.P1065Field
import CriticalFK.P1081Records

/-! Whole-sphere comparison interfaces. There is ONE auxiliary field and two
systems which are conditionally independent given it. Each system is Gibbs only
on the sides which avoid its own root. No bounded chart contains both root
disks, so `AdmissiblePair` (two BOUNDED disks) is not used here. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1065
open S10 P801 P1018

/-- Slot `n` of `S` is a direct child of `W` on side `s`, with inner side `u`. -/
def ChildAt (S : WallSystem) (W : S10.Wall) (s : Side) (n : ℕ) (X : S10.Wall) (u : Side) : Prop :=
  S n = some X ∧ DirectChild S W s X ∧ X.side u ⊆ W.side s

/-- The union of the open cells of the direct children, in the plane. -/
def childWindow (S : WallSystem) (W : S10.Wall) (s : Side) : Window :=
  win (pt ⁻¹' {z | ∃ n X u, ChildAt S W s n X u ∧ z ∈ X.side u})

/-- The height of the child cell at `z`; `c` on the carpet. The heights are NOT
functions of the stored levels: `c - 2λ` and `c + 2λ` are equal modulo the period. -/
def childValue (S : WallSystem) (W : S10.Wall) (s : Side) (κ : ℕ → ℝ) (c : ℝ) (z : ℂ) : ℝ :=
  if h : ∃ n X u, ChildAt S W s n X u ∧ pt z ∈ X.side u then κ (Nat.find h) else c

/-- Full Gaussian characters, crossing tests included, given a record on a
sigma-finite sample measure. Only recorded events of finite mass are tested. -/
structure PalmRecord {X : Type} (𝒢 : MeasurableSpace X) [mX : MeasurableSpace X]
    (M : Measure X) (R : Set X) (L g : X → PlaneField) (O : X → Window) : Prop where
  le : 𝒢 ≤ mX
  generated : @MeasurableSpace.CountablyGenerated X 𝒢
  lm : Measurable L
  gm : Measurable[𝒢] g
  om : Measurable[𝒢] O
  region : MeasurableSet[𝒢] R
  cond : ∀ E : Set X, MeasurableSet[𝒢] E → E ⊆ R → M E < ∞ → ∀ φ : PlaneTest,
    (∫ x in E, cis (L x φ) ∂M) =
      ∫ x in E, charGaussian (g x φ) (greenCov (points (O x)) φ φ) ∂M

/-- One root, one side: the field in a counted side which avoids the root is a
fresh Dirichlet field, given the wall, all walls outside the side and the
exterior; then its first layer of children. No statement about sides which
contain the root, and nothing about a second system. -/
def SideFresh (a : ST3.Sphere) (ρ : Measure WallSample) (s : Side) : Prop :=
  ∃ (𝓑 𝓒 : MeasurableSpace PalmSample) (R : Set PalmSample) (L gB gC : PalmSample → PlaneField)
    (OB OC : PalmSample → Window) (outer : PalmSample → Measure S10.Wall)
    (κ : PalmSample → ℕ → ℝ),
    𝓑 ≤ 𝓒 ∧ Measurable[𝓑] (Prod.snd : PalmSample → S10.Wall) ∧ Measurable[𝓑] outer ∧
    @Measurable PalmSample (ℕ → ℝ) Prod.instMeasurableSpace inferInstance κ ∧
    PalmRecord (mX := Prod.instMeasurableSpace) 𝓑 (wallCampbell ρ) R L gB OB ∧
    PalmRecord (mX := Prod.instMeasurableSpace) 𝓒 (wallCampbell ρ) R L gC OC ∧
    ∀ᵐ x ∂wallCampbell ρ, (x ∈ R ↔ a ∉ x.2.side s) ∧ (x ∈ R →
      outer x = (P203.wallCounting x.1.2).restrict {V | ¬ V.loop.trace ⊆ x.2.side s} ∧
      IsRealLift x.1.1 (L x) ∧
      (∀ c : ℝ, AngularTrace (L x) (sideChart x.2 s) c → c = x.2.datum s) ∧
      OB x = sideWindow x.2 s ∧ OC x = childWindow x.1.2 x.2 s ∧
      volume (points (sideWindow x.2 s) \ points (childWindow x.1.2 x.2 s)) = 0 ∧
      (∀ n X, x.1.2 n = some X → DirectChild x.1.2 x.2 s X →
        κ x n = x.2.datum s + 2 * heightGap ∨ κ x n = x.2.datum s - 2 * heightGap) ∧
      ∀ φ : PlaneTest, tsupport φ ⊆ points (sideWindow x.2 s) →
        gB x φ = x.2.datum s * mass φ ∧
        gC x φ = ∫ z, childValue x.1.2 x.2 s (κ x) (x.2.datum s) z * φ z)

/-- A spherical wall law which is Gibbs with respect to one root. -/
structure RootLaw (a : ST3.Sphere) (ρ : Measure WallSample) : Prop where
  probability : IsProbabilityMeasure ρ
  field : ρ.map Prod.fst = auxiliaryLaw
  valid : ∀ᵐ x ∂ρ, ValidSystem false x.2
  avoids : ∀ᵐ x ∂ρ, ∀ W, Occurs x.2 W → a ∉ W.loop.trace
  fresh : ∀ s, SideFresh a ρ s

/-- Physical data of a pair of sides: the base wall with its own system, the
other wall, and the difference of the two real heights in ONE lift. -/
structure Config where
  system : WallSystem
  base : S10.Wall
  side : Side
  other : S10.Wall
  oside : Side
  gap : ℝ

def Config.star (x : Config) : Prop :=
  x.other.side x.oside ⊆ x.base.side x.side → 2 * heightGap ≤ |x.gap| →
    ∃ X u, DirectChild x.system x.base x.side X ∧
      x.other.side x.oside ⊆ X.side u ∧ X.side u ⊆ x.base.side x.side

def Config.cross (x : Config) : Prop :=
  2 * heightGap ≤ |x.gap| →
    ¬ ProperBoundaryComponent (x.base.side x.side) (x.other.side x.oside)

/-- One experiment for a base wall and a second wall. `K` is normalized at the
base, `K'` at the other wall; they differ by one integer shift. -/
structure Overlap where
  Ω : Type
  [mΩ : MeasurableSpace Ω]
  [standard : StandardBorelSpace Ω]
  K : Ω → PlaneField
  K' : Ω → PlaneField
  system : Ω → WallSystem
  wall : Ω → S10.Wall
  side : Side
  other : Ω → S10.Wall
  oside : Side
  shifts : Ω → ℤ
  heights : Ω → ℕ → ℝ
  G : Set Ω
  base : MeasurableSpace Ω
  child : MeasurableSpace Ω
  baseMean : Ω → PlaneField
  childMean : Ω → PlaneField
  childOpen : Ω → Window

attribute [instance] Overlap.mΩ Overlap.standard

def Overlap.gap (d : Overlap) (ω : d.Ω) : ℝ :=
  (d.other ω).datum d.oside + (d.shifts ω : ℝ) * commonPeriod - (d.wall ω).datum d.side

def Overlap.config (d : Overlap) (ω : d.Ω) : Config :=
  ⟨d.system ω, d.wall ω, d.side, d.other ω, d.oside, d.gap ω⟩

def Overlap.U (d : Overlap) (ω : d.Ω) : Window := sideWindow (d.wall ω) d.side
def Overlap.V (d : Overlap) (ω : d.Ω) : Window := sideWindow (d.other ω) d.oside

/-- The base half: a fresh field in the base side, and its first layer. All of
these clauses survive conditioning on the base record. -/
structure IsBase (d : Overlap) (P : Measure d.Ω) : Prop where
  probability : IsProbabilityMeasure P
  measurable_system : Measurable d.system
  measurable_heights : Measurable d.heights
  measurable_wall : Measurable[d.base] d.wall
  base_le : d.base ≤ d.child
  base_generated : @MeasurableSpace.CountablyGenerated d.Ω d.base
  child_generated : @MeasurableSpace.CountablyGenerated d.Ω d.child
  valid : ∀ᵐ ω ∂P, ValidSystem false (d.system ω) ∧ Occurs (d.system ω) (d.wall ω)
  full_base : FullRecord d.base P ⊤ d.K d.baseMean d.U
  full_child : FullRecord d.child P ⊤ d.K d.childMean d.childOpen
  mean : ∀ᵐ ω ∂P, ∀ φ : PlaneTest, tsupport φ ⊆ points (d.U ω) →
    d.baseMean ω φ = (d.wall ω).datum d.side * mass φ ∧
    d.childMean ω φ = ∫ z, childValue (d.system ω) (d.wall ω) d.side (d.heights ω)
      ((d.wall ω).datum d.side) z * φ z
  layer : ∀ᵐ ω ∂P, d.childOpen ω = childWindow (d.system ω) (d.wall ω) d.side ∧
    volume (points (d.U ω) \ points (d.childOpen ω)) = 0 ∧
    ∀ n X, d.system ω n = some X → DirectChild (d.system ω) (d.wall ω) d.side X →
      d.heights ω n = (d.wall ω).datum d.side + 2 * heightGap ∨
        d.heights ω n = (d.wall ω).datum d.side - 2 * heightGap

/-- The other half: freshness in the other side given ITS OWN record, and
conditional independence given the field modulo the period. This half does
not survive conditioning on the base record, which sees part of that side.
So it is stated for a law `P₀` before conditioning, whose field has the law
`auxiliaryLaw`; `P` is `P₀` conditioned on an event `B` of the base record. -/
structure IsOverlap (d : Overlap) (P : Measure d.Ω) : Prop where
  isBase : IsBase d P
  lift : ∀ᵐ ω ∂P, d.K ω = shift (d.K' ω) ((d.shifts ω : ℝ) * commonPeriod)
  measurable_shifts : Measurable d.shifts
  other : ∃ (P₀ : Measure d.Ω) (B : Set d.Ω),
    IsProbabilityMeasure P₀ ∧ MeasurableSet[d.base] B ∧ P = ProbabilityTheory.cond P₀ B ∧
    P₀.map (fun ω => reduceField commonPeriod (d.K ω)) = auxiliaryLaw ∧
    (∀ᵐ ω ∂P₀, d.K ω = shift (d.K' ω) ((d.shifts ω : ℝ) * commonPeriod)) ∧
    ∃ (𝒪 : MeasurableSpace d.Ω) (g : d.Ω → PlaneField),
    @MeasurableSpace.CountablyGenerated d.Ω 𝒪 ∧ Measurable[𝒪] d.other ∧
    FullRecordOn (mΩ := d.mΩ) 𝒪 P₀ ⊤ d.G d.K' g d.V ∧
    Measurable[𝒪] (fun ω => if ω ∈ d.G then 0 else d.K' ω) ∧
    (∀ᵐ ω ∂P₀, ω ∈ d.G → (d.other ω).Valid ∧
      ∀ φ : PlaneTest, tsupport φ ⊆ points (d.V ω) →
        g ω φ = (d.other ω).datum d.oside * mass φ) ∧
    LQGMetric.CondIndepEv
      (MeasurableSpace.comap (fun ω => reduceField commonPeriod (d.K ω)) inferInstance)
      (d.child ⊔ MeasurableSpace.comap d.K inferInstance)
      (𝒪 ⊔ MeasurableSpace.comap d.K' inferInstance) P₀

/-- The joint record of the two sides, with the full mean `g`, harmonic with
density `v` in the open intersection. It contains the base record. -/
structure IsMeeting (d : Overlap) (P : Measure d.Ω) (ℛ : MeasurableSpace d.Ω)
    (g : d.Ω → PlaneField) (v : d.Ω → ℂ → ℝ) : Prop where
  isBase : IsBase d P
  base_le : d.base ≤ ℛ
  generated : @MeasurableSpace.CountablyGenerated d.Ω ℛ
  measurable_other : Measurable[ℛ] d.other
  measurable_shifts : Measurable[ℛ] d.shifts
  full : FullRecordOn (mΩ := d.mΩ) ℛ P ⊤ d.G d.K g (fun ω => d.U ω ⊓ d.V ω)
  failure : Measurable[ℛ] (fun ω => if ω ∈ d.G then 0 else d.K ω)
  valid : ∀ᵐ ω ∂P, ω ∈ d.G → (d.other ω).Valid
  mean : ∀ᵐ ω ∂P, ω ∈ d.G → Harmonic (points (d.U ω ⊓ d.V ω)) (v ω) ∧
    ∀ φ : PlaneTest, tsupport φ ⊆ points (d.U ω ⊓ d.V ω) → g ω φ = ∫ z, v ω z * φ z
  independent : LQGMetric.CondIndepEv
    (MeasurableSpace.comap d.K inferInstance ⊔ d.base) d.child ℛ P

/-- Boundary behaviour of the joint mean: between the two heights, equal to the
height of the other side when that is contained, and with its boundary values
on the arcs inside the base side. -/
def MeetingBounds (d : Overlap) (P : Measure d.Ω) (g : d.Ω → PlaneField)
    (v : d.Ω → ℂ → ℝ) : Prop :=
  ∀ᵐ ω ∂P, ω ∈ d.G →
    let c := (d.wall ω).datum d.side
    let e := c + d.gap ω
    (∀ z ∈ points (d.U ω ⊓ d.V ω), min c e ≤ v ω z ∧ v ω z ≤ max c e) ∧
    (d.V ω ≤ d.U ω → ∀ z ∈ points (d.V ω), v ω z = e) ∧
    P1081.PhysicalBoundaryTrace ⊤ (g ω) ((d.other ω).side d.oside) ((d.wall ω).side d.side) e

/-- The base record is trivial: in particular the base wall is constant. -/
def Frozen (d : Overlap) (P : Measure d.Ω) : Prop :=
  ∀ E : Set d.Ω, MeasurableSet[d.base] E → P E = 0 ∨ P E = 1

/-- Countably many experiments (none, if there are no walls) control EVERY predicate of the configurations
of the prescribed product, measurable or not. Lifts and heights are the real
ones: `c` and `e` are traces of one arbitrary lift of the common field. -/
def OverlapCover (a b : ST3.Sphere) (ρ σ : Measure WallSample)
    [IsFiniteMeasure ρ] [IsFiniteMeasure σ] : Prop :=
  ∃ (ι : Type) (_ : Countable ι) (d : ι → Overlap) (P : ∀ n, Measure (d n).Ω), (∀ n, IsOverlap (d n) (P n)) ∧
    ∀ A : Config → Prop, (∀ n, ∀ᵐ ω ∂P n, ω ∈ (d n).G → A ((d n).config ω)) →
      ∀ᵐ y ∂fullPair ρ σ, ∀ (W V : S10.Wall) (s t : Side) (h : PlaneField) (c e : ℝ),
        Occurs y.2.1 W → Occurs y.2.2 V → a ∉ W.side s → b ∉ V.side t →
        IsRealLift y.1 h → AngularTrace h (sideChart W s) c →
        AngularTrace h (sideChart V t) e → A ⟨y.2.1, W, s, V, t, e - c⟩

/-- Every configuration of a meeting satisfies STAR and crosscut exclusion. -/
def ConfigGood (x : Config) : Prop := x.star ∧ x.cross

end CriticalFK.P1065
