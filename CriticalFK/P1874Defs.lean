import CriticalFK.H20Defs
import CriticalFK.P705Walls

/-! P1874: `H20.Gap5` (`H20.SmallWalls`), the words of the plan. A place y = (z,a) is the map w ↦ z + a w; the prototype place is (0,1), the
small place at scale t is (10 - 10 t, t). `spots` is a finite measure on places with the null sets of Lebesgue measure. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1874
open I01 P567

abbrev Place := ℂ × ℂ
abbrev near : Window := ⟨Metric.ball 10 5, Metric.isOpen_ball⟩
abbrev wide : Window := ⟨Metric.ball 10 8, Metric.isOpen_ball⟩
abbrev NearRead := S15.LocalPair near × PassageProfiles

/-- The near read at the place y, no additional height. -/
def placeRead {Ω : Type} [MeasurableSpace Ω] (x : OrdinaryData Ω) (ξ : ℝ) (i : ℤ) (y : Place) (ω : OrdinaryFieldSample Ω) : NearRead :=
  (S16.localFields near (zoomFields y.1 y.2 0 (ordinaryFields x ω)),
    (fun q => movedTest y.1 y.2 (ordinaryProfiles x ξ i ω.1).1 (supportCoordinate (Metric.closedBall 10 4) q)),
    fun q => movedTest y.1 y.2 (ordinaryProfiles x ξ i ω.1).2 (supportCoordinate (Metric.closedBall 10 4) q))

theorem smallRead_eq {Ω : Type} [MeasurableSpace Ω] (x : OrdinaryData Ω) (ξ : ℝ) (i : ℤ) (t : ℝ) :
    H20.smallRead x ξ i t = placeRead x ξ i (10 - 10 * t, t) := rfl

/-- The chart in which the place y is the small place: wide t y ∘ (small place) = y. -/
def wideChart (t : ℝ) (y : Place) : Place := (y.1 + 10 * y.2 - 10 * (y.2 / t), y.2 / t)

/-- In the chart `wideChart t y` a whole wall lies between the place and the circle of radius 8 around 10. -/
def Good (t : ℝ) (y : Place) (F : FieldPair) : Prop :=
  P705.Enclosed (Metric.closedBall 10 (5 * t)) wide (zoomFields (wideChart t y).1 (wideChart t y).2 0 F)

/-- Places whose wide chart avoids the marks 0 and 1. -/
def freePlaces (t : ℝ) : Set Place := {y | y.2 ≠ 0 ∧ FreeDisk (wideChart t y).1 (wideChart t y).2 10 8}

/-- A finite measure on places with the null sets of Lebesgue measure. -/
def spots : Measure Place := (volume : Measure Place).toFinite

instance : IsFiniteMeasure spots := by unfold spots; infer_instance

/-- The event E at the place y, inside a wall. -/
def walledHit {Ω : Type} [MeasurableSpace Ω] (x : OrdinaryData Ω) (ξ : ℝ) (t : ℝ) (i : ℤ) (E : Set NearRead) (y : Place) : ℝ≥0∞ :=
  ordinaryFieldLaw x {ω | placeRead x ξ i y ω ∈ E ∧ Good t y (ordinaryFields x ω)}

/-! ### The interfaces -/

/-- From the prototype to one place: every event keeps a positive probability, uniformly in offset and event. -/
def ToPlaces {Ω : Type} [MeasurableSpace Ω] (x : OrdinaryData Ω) (ξ : ℝ) : Prop :=
  ∀ y : Place, y.2 ≠ 0 → FreeDisk y.1 y.2 10 5 → ∀ p : ℝ≥0∞, 0 < p → ∃ q : ℝ≥0∞, 0 < q ∧
    ∀ (i : ℤ) (E : Set NearRead), MeasurableSet E → p ≤ ordinaryFieldLaw x (nearRead x ξ i ⁻¹' E) →
      q ≤ ordinaryFieldLaw x (placeRead x ξ i y ⁻¹' E)

/-- The read, and the two fields in the chart of the place, are jointly measurable in place and sample, up to a null set. -/
def JointRead {Ω : Type} [MeasurableSpace Ω] (x : OrdinaryData Ω) (ξ : ℝ) : Prop :=
  (∀ i : ℤ, AEMeasurable (fun s : Place × OrdinaryFieldSample Ω => placeRead x ξ i s.1 s.2) (spots.prod (ordinaryFieldLaw x))) ∧
  AEMeasurable (fun s : Place × OrdinaryFieldSample Ω => zoomFields s.1.1 s.1.2 0 (ordinaryFields x s.2)) (spots.prod (ordinaryFieldLaw x))

/-- The chart in which the points m.1, m.2 are 0 and 1. -/
def redrawn (m : ℂ × ℂ) (F : FieldPair) : FieldPair := zoomFields m.1 (m.2 - m.1) 0 F

/-- The old marks 0, 1 in this chart. -/
def oldMarks (m : ℂ × ℂ) : ℂ × ℂ := (-m.1 / (m.2 - m.1), (1 - m.1) / (m.2 - m.1))

/-- All profiles of the tests in K, moved to the chart z + a w. -/
def moveRead (z a : ℂ) (K : Set ℂ) (v : PassageProfiles) : PassageProfiles :=
  (fun q => movedTest z a v.1 (supportCoordinate K q), fun q => movedTest z a v.2 (supportCoordinate K q))

def keepRead (K : Set ℂ) (v : PassageProfiles) : PassageProfiles :=
  (fun q => v.1 (supportCoordinate K q), fun q => v.2 (supportCoordinate K q))

/-- The conditional law of all profiles at offset i, given the two fields. -/
def profileKernel {Ω : Type} [MeasurableSpace Ω] (x : OrdinaryData Ω) (ξ : ℝ) (i : ℤ) [IsFiniteMeasure (ordinaryFieldLaw x)] :
    Kernel FieldPair PassageProfiles :=
  condDistrib (fun ω : OrdinaryFieldSample Ω => ordinaryProfiles x ξ i ω.1) (ordinaryFields x) (ordinaryFieldLaw x)

/-- The marks 0 and 1 can be drawn again, given the two fields (`m F`: two area points): they fall outside every disk with positive
probability, new fields with the old marks have no new null sets, and the kernel of the profiles is moved by the change of the chart. -/
def Redraw {Ω : Type} [MeasurableSpace Ω] (x : OrdinaryData Ω) (ξ : ℝ) : Prop :=
  ∃ m : Kernel FieldPair (ℂ × ℂ), IsMarkovKernel m ∧
    (∀ᵐ F ∂fieldLaw x, ∀ R : ℝ, 0 < m F {y | y.1 ≠ y.2 ∧ R < ‖y.1‖ ∧ R < ‖y.2‖}) ∧
    AEMeasurable (fun s : FieldPair × (ℂ × ℂ) => (redrawn s.2 s.1, oldMarks s.2)) (fieldLaw x ⊗ₘ m) ∧
    (fieldLaw x ⊗ₘ m).map (fun s => (redrawn s.2 s.1, oldMarks s.2)) ≪ fieldLaw x ⊗ₘ m ∧
    ∀ (_ : IsFiniteMeasure (ordinaryFieldLaw x)) (i : ℤ), ∀ᵐ s ∂fieldLaw x ⊗ₘ m, s.2.1 ≠ s.2.2 ∧ ∀ R : ℕ,
      (profileKernel x ξ i (redrawn s.2 s.1)).map (keepRead (Metric.closedBall 0 R)) =
        (profileKernel x ξ i s.1).map (moveRead s.2.1 (s.2.2 - s.2.1) (Metric.closedBall 0 R))

/-- From spread places to spread places off the marks. -/
def Spread {Ω : Type} [MeasurableSpace Ω] (x : OrdinaryData Ω) (ξ : ℝ) : Prop :=
  ∀ (t : ℝ) (c : ℝ≥0∞), 0 < t → t ≤ 1 → 0 < c → ∃ c' : ℝ≥0∞, 0 < c' ∧ ∀ (i : ℤ) (E : Set NearRead), MeasurableSet E →
    c ≤ ∫⁻ y, walledHit x ξ t i E y ∂spots → c' ≤ ∫⁻ y in freePlaces t, walledHit x ξ t i E y ∂spots

/-- From spread places off the marks to the small place. -/
def ToSmall {Ω : Type} [MeasurableSpace Ω] (x : OrdinaryData Ω) (ξ : ℝ) : Prop :=
  ∀ (t : ℝ) (c : ℝ≥0∞), 0 < t → t ≤ 1 → 0 < c → ∃ p' : ℝ≥0∞, 0 < p' ∧ ∀ (i : ℤ) (E : Set NearRead), MeasurableSet E →
    c ≤ ∫⁻ y in freePlaces t, walledHit x ξ t i E y ∂spots →
      p' ≤ ordinaryFieldLaw x (H20.smallRead x ξ i t ⁻¹' E ∩ ordinaryFields x ⁻¹' H20.smallPlaceWall t)

/-- Small walls exist at all places at once. -/
def WallsAtScale {Ω : Type} [MeasurableSpace Ω] (x : OrdinaryData Ω) : Prop :=
  ∀ η : ℝ≥0∞, 0 < η → ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ ∀ y : Place, y.2 ≠ 0 →
    ordinaryFieldLaw x {ω | ¬ Good t y (ordinaryFields x ω)} ≤ η

end CriticalFK.P1874
