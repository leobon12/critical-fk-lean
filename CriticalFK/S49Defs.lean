import CriticalFK.S41DefsLaws
import CriticalFK.S08DefsPalmLimits
import CriticalFK.S43Statements

/-! S49, definitions 1: the disk seen from an area mark, the sphere seen from
two area marks, the length on a circle, charts of the two sides of a loop.

**The disk with an area mark** `discLaw γ l`: a field on the punctured disk `0 < |u| < 1`, mark at 0, a length-typical boundary point (the ROOT)
at 1. No quotient is needed: this chart is unique. It has the density `l² v⁻¹ exp(-l²/v) dv` of the area `v`, an infinite measure.
Because the root is typical, the field has a logarithmic singularity at 1; in a chart turned by an independent uniform angle (`spunLaw`) it has
none (`E1_polar`).
**The sphere with two area marks** `twoEnded`: a field on `ℂ \ {0}`, marks 0 and ∞, area density `v⁻¹ dv`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.S49

/-! ## Windows and charts -/

/-- The ring `δ < |u| < 1`. -/
def ring (δ : ℝ) : Set ℂ := {u | δ < ‖u‖ ∧ ‖u‖ < 1}
def ringWin (δ : ℝ) : Window := win (ring δ)
/-- The punctured disk. -/
abbrev pWin : Window := ringWin 0
abbrev PField := Fld pWin

/-- Finite points of a set of the sphere. -/
def flat (A : Set Sph) : Set ℂ := pt ⁻¹' A

/-- Möbius map of the disk, `0 ↦ z`, `1 ↦ -1`. -/
def rootMap (z u : ℂ) : ℂ :=
  let a : ℂ := -(1 + z) / (1 + star z)
  (z + a * u) / (1 + star z * a * u)

/-- Möbius map of the disk onto `ℍ`, `0 ↦ w`, `1 ↦ 0`. -/
def rootH (w u : ℂ) : ℂ := w * star w * (1 - u) / (star w - w * u)

/-! ## The disk with an area mark and a typical root -/

/-- A disk of S04 (field in the strip, whose ends are two typical boundary points) with a mark `z` in the unit disk, in the chart with the mark
at 0 and the end `-∞` of the strip (the point -1 of the disk) at 1. -/
def discOf (γ : ℝ) (d : S04.DiskState × ℂ) : PField :=
  chg γ pWin (fun u => Complex.log (S04.uncayley (rootMap d.2 u))) d.1.1

/-- The disk of length `l` with a mark from its area. -/
def markedDisk (γ l : ℝ) : Measure (S04.DiskState × ℂ) :=
  (S04.diskLaw γ l).bind fun d => (d.2.1 : Measure ℂ).map (Prod.mk d)

/-- `D°(l)`: root at 1, mark at 0. Not a probability: the mass is the mean area, infinite at `γ = 2`. -/
def discLaw (γ l : ℝ) : Measure PField := (markedDisk γ l).map (discOf γ)

/-- Turning a field on the punctured disk by the angle `θ`. -/
def turnBy (γ θ : ℝ) (h : PField) : PField := chg γ pWin (fun u => Complex.exp (θ * Complex.I) * u) h

def angleLaw : Measure ℝ := (ENNReal.ofReal (2 * Real.pi))⁻¹ • volume.restrict (Ioo 0 (2 * Real.pi))

/-- `D°(l)` turned by an independent uniform angle: the root is forgotten. -/
def spunLaw (γ l : ℝ) : Measure PField := (angleLaw.prod (discLaw γ l)).map fun p => turnBy γ p.1 p.2

/-! ## Length on the unit circle -/

/-- Flat chart near the unit circle, cut at -1 (a point without mass): `z ↦ exp(iz)` maps it into the ring. -/
def slab (δ : ℝ) : Window := win {z | 0 < z.im ∧ δ < Real.exp (-z.im) ∧ |z.re| < Real.pi}

/-- The length measure on the unit circle of a field on a ring, in the units of S04. -/
def circleLen (γ : ℝ) {δ : ℝ} (h : Fld (ringWin δ)) : Measure ℂ :=
  ENNReal.ofReal (S04.boundaryScale γ) •
    (S04.boundaryInitial γ (Ioo (-Real.pi) Real.pi) (chg γ (slab δ) (fun z => Complex.exp (Complex.I * z)) h)).map
      fun x : ℝ => Complex.exp (Complex.I * x)

/-- The perimeter. -/
def perim (γ : ℝ) {δ : ℝ} (h : Fld (ringWin δ)) : ℝ≥0∞ := circleLen γ h univ

/-- Boundary length is covariant in every conformal collar chart of this field. -/
def Charted (h : PField) : Prop := ∀ (r : ℝ) (χ : ℂ → ℂ),
  0 ≤ r → r < 1 → DifferentiableOn ℂ χ (ring r) →
  ContinuousOn χ (ring r ∪ S04.boundaryCircle) → InjOn χ (ring r ∪ S04.boundaryCircle) →
  χ '' ring r ⊆ ring 0 → χ '' S04.boundaryCircle = S04.boundaryCircle →
  (circleLen 2 (chg 2 (ringWin r) χ h)).map χ = circleLen 2 h

/-- The point of the circle at the fraction `t` of the length, counterclockwise from 1. -/
def label (γ : ℝ) {δ : ℝ} (h : Fld (ringWin δ)) (t : ℝ) : ℂ := S04.boundaryLabel (circleLen γ h) 1 t

/-- The same disk with the root moved by the fraction `t` of the length. -/
def moveRoot (γ t : ℝ) (h : PField) : PField := chg γ pWin (fun u => label γ h t * u) h

/-- Total area of a surface. -/
def mass (γ : ℝ) {U : Window} (h : Fld U) : ℝ≥0∞ := S41.area γ h univ

/-! ## The disk from its polar coordinates around the mark -/

/-- Lateral part (mean 0 on all circles) of the field with free boundary on the disk. -/
def latD (x y : ℂ) : ℝ := -Real.log ‖x - y‖ - Real.log ‖1 - x * star y‖ + Real.log (max ‖x‖ ‖y‖)
def halfLat : Measure PField := gaussField pWin latD

/-- Below 2: `(b, G)`, radial part `c + B_t - (Q-γ)t`, `t = -log|u|`; `c` is chosen so that the perimeter is `l`. -/
def polarBelow (γ l : ℝ) (p : MoT.HalfPath × PField) : PField :=
  p.2 + regular pWin fun u => 2 / γ * Real.log (l / (perim γ p.2).toReal) +
    p.1 (-Real.log ‖u‖).toNNReal + (Q γ - γ) * Real.log ‖u‖ - Q γ * Real.log ‖u‖

/-- Two Bessel paths (as in `S01.radialDeficit`), the lateral field, the height `M` of the maximum of the radial part above its value on the circle. -/
abbrev PolarSample := (S01.VectorPath × S01.VectorPath) × PField × ℝ
def polarLaw : Measure PolarSample :=
  (S01.vectorWiener.prod S01.vectorWiener).prod (halfLat.prod (volume.restrict (Ioi 0)))

/-- Deficit `R` below the maximum, a two-sided Bessel process of dimension 3 (`S01.radialDeficit 0`). -/
def deficit (w : S01.VectorPath × S01.VectorPath) (t : ℝ) : ℝ := S01.radialDeficit 0 (w.1, w.2, 0) t

/-- Last time at which the deficit on the outer side is at most `M`: the distance (in `log|u|`) of the maximum from the circle. -/
def lastTime (w : S01.VectorPath × S01.VectorPath) (M : ℝ) : ℝ := sSup {t | 0 ≤ t ∧ deficit w t ≤ M}

/-- Value of the radial part on the circle, when the perimeter is `l`. -/
def edgeValue (l : ℝ) (G : PField) : ℝ := Real.log (l / (perim 2 G).toReal)

/-- At 2: the radial part is seen from its maximum `c + M`, which it takes on the circle `|u| = exp(-T)`. -/
def polarDisk (l : ℝ) (p : PolarSample) : PField :=
  p.2.1 + regular pWin fun u => edgeValue l p.2.1 + p.2.2 -
    deficit p.1 (Real.log ‖u‖ + lastTime p.1 p.2.2) - 2 * Real.log ‖u‖

/-! ## The sphere with two area marks -/

abbrev CField := S01.CylinderField

/-- Height of the maximum of the radial part, and the field, centred at the circle of the maximum. -/
def twoEndedAt (p : ℝ × S01.ShapeSample) : CField := S01.chargedCylinder 2 (shift (S01.cylinderShape 0 p.2) p.1)
def heightLaw : Measure (ℝ × S01.ShapeSample) := ((2 : ℝ≥0∞) • volume).prod S01.shapeLaw
/-- Two area marks at 0 and ∞. The measure `2 dm` on the height is `dv/v` for the area. -/
def twoEnded : Measure CField := heightLaw.map twoEndedAt

/-- The part `0 < |z| < e^K`. -/
def coreWin (K : ℝ) : Window := win {z | z ≠ 0 ∧ ‖z‖ < Real.exp K}

/-- The disk centred at the circle of its maximum, on `0 < |z| < e^K` (0 if this is not in the disk), with the height of the maximum. -/
def centredDisk (K l : ℝ) (p : PolarSample) : ℝ × Fld (coreWin K) :=
  let T := lastTime p.1 p.2.2
  (edgeValue l p.2.1 + p.2.2, if K < T then chg 2 (coreWin K) (fun z => (Real.exp (-T) : ℂ) * z) (polarDisk l p) else 0)
def centredSphere (K : ℝ) (p : ℝ × S01.ShapeSample) : ℝ × Fld (coreWin K) := (p.1, restrictField (coreWin K) (twoEndedAt p))

/-! ## The two loop laws -/

/-- Nested CLE4 of the unit disk, and of the whole plane, through the free field (S43). -/
def nestP : ProbabilityMeasure ST3.LoopCollection := Classical.epsilon (S43.IsNestedCLE4In (S43.disk 1))
def wholeP : ProbabilityMeasure ST3.LoopCollection := Classical.epsilon S43.IsWholePlaneNestedCLE4
def nest : Measure ST3.LoopCollection := nestP
def whole : Measure ST3.LoopCollection := wholeP

/-- The loops contained in a set. -/
def within (A : Set Sph) (Γ : ST3.LoopCollection) : ST3.LoopCollection where
  multiplicity a := if a.val.trace ⊆ A then Γ.multiplicity a else 0
  locallyFinite ε hε := (Γ.locallyFinite ε hε).subset fun a ha => ⟨ha.1, fun h => ha.2 (by simp [h])⟩

/-! ## Checks -/

theorem rootMap_zero (z : ℂ) : rootMap z 0 = z := by simp [rootMap]
theorem rootH_zero {w : ℂ} (hw : w ≠ 0) : rootH w 0 = w := by
  have : star w ≠ 0 := by simpa using hw
  simp only [rootH, mul_zero, sub_zero, mul_one]
  exact mul_div_cancel_right₀ w this
theorem rootH_one (w : ℂ) : rootH w 1 = 0 := by simp [rootH]

/-- The root of the disk is the end `-∞` of the strip. -/
theorem rootMap_one {z : ℂ} (hz : ‖z‖ < 1) : rootMap z 1 = -1 := by
  have h1 : 1 + star z ≠ 0 := by
    intro h
    have : star z = -1 := by linear_combination h
    have h2 : ‖star z‖ = 1 := by rw [this]; simp
    rw [norm_star] at h2; linarith
  have h2 : 1 - star z * z ≠ 0 := by
    have e : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [← Complex.normSq_eq_norm_sq]; exact (Complex.normSq_eq_conj_mul_self).symm
    rw [e, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.ofReal_ne_zero]
    nlinarith [norm_nonneg z]
  have e1 : z + -(1 + z) / (1 + star z) * 1 = -(1 - star z * z) / (1 + star z) := by field_simp; ring
  have e2 : 1 + star z * (-(1 + z) / (1 + star z)) * 1 = (1 - star z * z) / (1 + star z) := by field_simp; ring
  simp only [rootMap]
  rw [e1, e2, neg_div, neg_div, div_self (div_ne_zero h2 h1)]

example : S04.uncayley (-1) = 0 := by simp [S04.uncayley]
example : (0 : ℂ) ∉ ring 0 := by simp [ring]
instance : IsProbabilityMeasure nest := by unfold nest; infer_instance
instance : IsProbabilityMeasure whole := by unfold whole; infer_instance
instance : IsProbabilityMeasure halfLat := by unfold halfLat; infer_instance

end CriticalFK.S49
