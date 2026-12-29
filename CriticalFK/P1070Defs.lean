import CriticalFK.P1081Records
import CriticalFK.P1070Reduction
import CriticalFK.P206SideFullKernel

/-! Interfaces for the comparison of the two selected parity systems.
One wall of the first system is the FROZEN root, with a fresh field in each
of its sides; a wall of the second system is selected by its place in a
nested chain and is a local set of that field. Only one root is ever
frozen, so no unconditional disk law is asserted for the second wall. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1070
open S10 P801

/-- The counting law of a marked wall of one preliminary system. -/
abbrev cam (p : Bool) : Measure PalmSample := wallCampbell (preliminaryLaw p)

/-- A local wall under a fixed root: the full conditional record, no bounds
and no traces. `e` is the mean of the marked side in the root's lift. -/
structure LocalWall (D : P1081.SphereSample) where
  record : MeasurableSpace D.Ω
  G : Set D.Ω
  other : D.Ω → S10.Wall
  side : Side
  e : D.Ω → ℝ
  g : D.Ω → Fld D.U
  v : D.Ω → ℂ → ℝ
  measurable_other : Measurable[record] other
  measurable_e : Measurable[record] e
  full : FullRecordOn (mΩ := D.mΩ) record D.P D.U G D.h g
    (fun ω => D.U ⊓ sideWindow (other ω) side)
  failure_record : Measurable[record] (fun ω => if ω ∈ G then 0 else D.h ω)
  valid : ∀ᵐ ω ∂D.P, ω ∈ G → (other ω).Valid
  mean : ∀ᵐ ω ∂D.P, ω ∈ G →
    Harmonic (points (D.U ⊓ sideWindow (other ω) side)) (v ω) ∧
    ∀ φ : Test D.U,
      tsupport φ ⊆ points (D.U ⊓ sideWindow (other ω) side) →
      g ω φ = ∫ z, v ω z * φ z

/-- A place in a nested chain: the marked side contains the rational point
`z`, avoids the ball of radius `1/(r+1)` around the rational point `z'`, and
exactly `k` larger sides of the system do the same. -/
structure Place where
  z : ℕ
  z' : ℕ
  r : ℕ
  k : ℕ

def Place.ball (i : Place) : Set ST3.Sphere := Metric.ball (P209.rp i.z') (1 / ((i.r : ℝ) + 1))

def Place.larger (i : Place) (S : WallSystem) (A : Set ST3.Sphere) : Set (Set ST3.Sphere) :=
  {C | ∃ X v, Occurs S X ∧ X.side v = C ∧ A ⊂ C ∧ Disjoint C i.ball}

def Picked (i : Place) (S : WallSystem) (V : S10.Wall) (u : Side) : Prop :=
  Occurs S V ∧ P209.rp i.z ∈ V.side u ∧ Disjoint (V.side u) i.ball ∧
    (i.larger S (V.side u)).Finite ∧ (i.larger S (V.side u)).ncard = i.k

/-- A Borel lift, and the disintegration of the counting law on the root. -/
structure RootKernel (p : Bool) (L : PalmSample → PlaneField)
    (K : Kernel S10.Wall PalmSample) : Prop where
  lift_measurable : Measurable L
  lift_eq : ∀ᵐ x ∂cam p, L x = liftAtWall x.1.1 x.2
  markov : IsMarkovKernel K
  joint : (cam p).map (fun x => (x.2, x)) = ((cam p).map Prod.snd).compProd K

/-- The almost sure properties of one root used below. -/
def GoodRoot (L : PalmSample → PlaneField) (K : Kernel S10.Wall PalmSample)
    (W : S10.Wall) (s : Side) : Prop :=
  W.Valid ∧ (K W).map (fun x => restrictField (sideWindow W s) (L x)) =
    gffLaw (sideWindow W s) (fun _ => W.datum s)

/-- The field in one side of the frozen root; its law is unconditional. -/
@[reducible] def rootSample {p : Bool} {L : PalmSample → PlaneField}
    {K : Kernel S10.Wall PalmSample} (hr : RootKernel p L K) {W : S10.Wall} {s : Side}
    (hg : GoodRoot L K W s) : P1081.SphereSample where
  Ω := PalmSample
  P := K W
  probability := hr.markov.isProbabilityMeasure W
  wall := W
  valid := hg.1
  side := s
  c := W.datum s
  h := fun x => restrictField (sideWindow W s) (L x)
  measurable_h := (Lib.N25_2.measurable_restrictField le_top).comp hr.lift_measurable
  law_h := hg.2

/-- The walls with a given place, as ONE measurable readout on the counting
law, together with their mean in the lift of the root. -/
structure Readout (p q : Bool) (L : PalmSample → PlaneField) (i : Place) (u : Side)
    (G : Set PalmSample) (V : PalmSample → S10.Wall) (e : PalmSample → ℝ) : Prop where
  event : MeasurableSet G
  wall : Measurable V
  mean : Measurable e
  spec : ∀ᵐ x ∂cam p, (x ∈ G ↔ ∃ X, Picked i (walls q x.1.1) X u) ∧
    (x ∈ G → Picked i (walls q x.1.1) (V x) u ∧ e x = realSideMean (L x) (V x) u)

/-- For almost every root the readout is a local wall. `B` is an extra
property of the harmonic mean, trivial in the first use. -/
def RootedRecords (B : (D : P1081.SphereSample) → LocalWall D → Prop) : Prop :=
  ∀ (p q : Bool) (L : PalmSample → PlaneField) (K : Kernel S10.Wall PalmSample)
    (hr : RootKernel p L K) (i : Place) (u : Side),
    ∃ G V e, Readout p q L i u G V e ∧
      ∀ᵐ W ∂(cam p).map Prod.snd, ∀ (s : Side) (hg : GoodRoot L K W s),
        ∃ M : LocalWall (rootSample hr hg),
          M.G = G ∧ M.other = V ∧ M.e = e ∧ M.side = u ∧ B _ M

/-- Mean between the two side means, for boundaries which touch. Without a
contact the intersection may be an annulus; that case is not needed. -/
def MeanBetween (D : P1081.SphereSample) (M : LocalWall D) : Prop :=
  ∀ᵐ ω ∂D.P, ω ∈ M.G → ((M.other ω).loop.trace ∩ D.wall.loop.trace).Nonempty →
    ∀ z ∈ points (D.U ⊓ sideWindow (M.other ω) M.side),
      min D.c (M.e ω) ≤ M.v ω z ∧ M.v ω z ≤ max D.c (M.e ω)

/-- The plane lift which carries the trace of the local wall. -/
def CarriesTrace (D : P1081.SphereSample) (M : LocalWall D) (T : D.Ω → PlaneField) : Prop :=
  ∀ᵐ ω ∂D.P, ω ∈ M.G → restrictField D.U (T ω) = D.h ω ∧
    AngularTrace (T ω) (sideChart (M.other ω) M.side) (M.e ω)

end CriticalFK.P1070
