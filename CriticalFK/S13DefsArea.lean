import CriticalFK.S13DefsReference
import CriticalFK.S03DefsUnits

/-! Exact-area versions are weighted outside laws followed by substitution.
They are never conditional probabilities on a null continuum area event. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace CriticalFK.S13

/-- The span-two lattice normalization is supplied by S09; the limit is `d_u`.
In particular nonpositive residual area has weight zero. -/
def residualAreaWeight (perimeter rest : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (S03.d perimeter (1 - rest))

/-- Unnormalized exact-area version; all retained payloads remain untouched.
`substitute` must retain/recover the local `(S_b,I_b,G_b)` tuple: a theorem
asserts that property, rather than silently discarding it in this operation. -/
def exactAreaVersion {B Y U : Type*} [MeasurableSpace B] [MeasurableSpace Y]
    [MeasurableSpace U] (P : Measure (B × U)) (perimeter rest : B → ℝ)
    (substitute : B → Y) : Measure (Y × U) :=
  (P.withDensity (fun z => residualAreaWeight (perimeter z.1) (rest z.1))).map
    (fun z => (substitute z.1, z.2))

/-- A specified probability version only after the total-mass target is proved. -/
def exactAreaProbability {B Y U : Type*} [MeasurableSpace B] [MeasurableSpace Y]
    [MeasurableSpace U] (cemetery : Y × U) (P : Measure (B × U))
    (perimeter rest : B → ℝ) (substitute : B → Y) : Measure (Y × U) :=
  normalizeOr cemetery (exactAreaVersion P perimeter rest substitute)

@[simp] theorem residualAreaWeight_at_one (u : ℝ) : residualAreaWeight u 1 = 0 := by
  simp [residualAreaWeight, S03.d]

theorem residualAreaWeight_above_one (u a : ℝ) (ha : 1 ≤ a) :
    residualAreaWeight u a = 0 := by
  have h : ¬ 0 < 1 - a := by linarith
  simp [residualAreaWeight, S03.d, h]

@[simp] theorem exactAreaVersion_zero {B Y U : Type*}
    [MeasurableSpace B] [MeasurableSpace Y] [MeasurableSpace U]
    (p a : B → ℝ) (t : B → Y) : exactAreaVersion (0 : Measure (B × U)) p a t = 0 := by
  simp [exactAreaVersion]

/-- Coordinates of the same raw object in the new fixed perimeter unit.
Cost conversion is explicit and independent of the length/time/area ratios. -/
def convertUnits (ratio costRatio : ℝ) (x : ℝ × ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ × ℝ :=
  (x.1 / ratio, x.2.1 / ratio, x.2.2.1 / ratio ^ 2, x.2.2.2 / costRatio)

@[simp] theorem convertUnits_one (x : ℝ × ℝ × ℝ × ℝ) : convertUnits 1 1 x = x := by
  simp [convertUnits]

end CriticalFK.S13
