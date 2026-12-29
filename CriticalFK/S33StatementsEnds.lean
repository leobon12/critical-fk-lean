import CriticalFK.S01StatementsLimit
import CriticalFK.ST2Named

/-! # S33: the two ends of an ordinary quantum sphere are independent area samples

Duplantier, Miller and Sheffield, "Liouville quantum gravity as a mating of trees", Proposition A.13, for `0 < γ < 2`. The paper uses it on
page 17 for (2.5) and on page 179.

Model: the library proves the same theorem for the two marks of the DISK, with boundary length and the half-plane:
`MoT.S24N8A.n8_rooted` (files `S24N7*`, `S24N8*`: a bead seen from a point of its boundary), `MoT.S24N9A.n9a` (files `S24N9A*`: three equal
logarithms are symmetric), `MoT.S24N9B.resample` (files `S24N9B*`: both marks). Here: the plane, area, weight `4 - γ²`.

Constants. `a = MoT.coneDrift γ (4 - γ²) = Q - γ = 2/γ - γ/2`. The radial part of the sphere has variance ONE (two for the disk) and drift `-a`
from its maximum `m`, whose intensity is `2 a e^{-2 a m} dm`; times Lebesgue measure of the shift this is, up to a constant,
`e^{-2 a u} du ⊗ (u + B_t - a |t|)`. The insertion of the area adds `γ (-log|z - x| + log⁺|z| + log⁺|x|)` and the factor `e^{γ u}`. So at the
mark `x = 1` the mean is `-γ log|z| - γ log|z - 1| + (2 γ - 4/γ) log⁺|z|` and the density of the constant is `e^{(2 γ - 4/γ) u}`. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.S33

/-- A function of (field on the plane, marked point) which does not depend on the chart `(ℂ; 0, ∞)`: the same for the field read in
`z ↦ a z`, `a` complex and not zero, with the marked point `x / a`. -/
def ChartFree (γ : ℝ) (F : PlaneField × ℂ → ℝ≥0∞) : Prop :=
  ∀ (h : PlaneField) (x a : ℂ), a ≠ 0 → F (MoT.chg γ ⊤ (MoT.mulChart a) h, x / a) = F (h, x)

/-- The mean of the sphere seen from an area sample which is put at `1`: three equal logarithms, at `0`, `1` and `∞`. -/
def tagMean (γ : ℝ) (z : ℂ) : ℝ :=
  -γ * Real.log ‖z‖ - γ * Real.log ‖z - 1‖ + (2 * γ - 4 / γ) * Real.posLog ‖z‖

/-- The field `G + tagMean + u`; `G` is the free field in the plane with mean zero on the unit circle (`S01.wholePlaneLaw`). -/
def tagField (γ : ℝ) (G : PlaneField) (u : ℝ) : PlaneField := shift (G + regular ⊤ (tagMean γ)) u

/-- **The sphere seen from an area sample** (the sphere version of `MoT.S24N8A.n8_rooted`, DMS Lemma A.10 and the display before A.13).
from: nothing (library only). -/
def Rooted : Prop :=
  ∀ γ ∈ Ioo (0 : ℝ) 2, ∃ C : ℝ≥0∞, C ≠ 0 ∧ C ≠ ⊤ ∧
    ∀ F : PlaneField × ℂ → ℝ≥0∞, Measurable F → ChartFree γ F →
      ∫⁻ h, ∫⁻ x, F (h, x) ∂MoT.planeArea γ h ∂MoT.sphereField γ (4 - γ ^ 2) =
        C * ∫⁻ u : ℝ, ENNReal.ofReal (Real.exp ((2 * γ - 4 / γ) * u)) *
          ∫⁻ G, F (tagField γ G u, 1) ∂S01.wholePlaneLaw

/-- **One end is moved to an area sample** (the sphere version of `MoT.S24N9A.swap_first`): the end `0` and the sample change places by a
translation, the end `∞` stays. `F` depends on the field only, up to the chart `(ℂ; 0, ∞)`.
from: Rooted. -/
def Reroot : Prop :=
  ∀ γ ∈ Ioo (0 : ℝ) 2, ∀ F : PlaneField → ℝ≥0∞, Measurable F →
    (∀ (h : PlaneField) (a : ℂ), a ≠ 0 → F (MoT.chg γ ⊤ (MoT.mulChart a) h) = F h) →
      ∫⁻ h, MoT.planeArea γ h univ * F h ∂MoT.sphereField γ (4 - γ ^ 2) =
        ∫⁻ h, ∫⁻ x, F (MoT.chg γ ⊤ (fun z => z + x) h) ∂MoT.planeArea γ h ∂MoT.sphereField γ (4 - γ ^ 2)

/-- The unit area sphere with its two ends as first and third mark and one area sample as the second. -/
def endMarks (x : ST2.Sphere) : Fin 3 → ST2.Sphere := ![pt 0, x, pole]
def endSamples (γ : ℝ) : Measure ST2.SubcriticalSample :=
  (ST2.ordinarySphere γ).bind fun h => (ST2.originalArea γ h).map fun x => (h, endMarks x)

/-- **DMS Proposition A.13 for the unit area sphere**, in the words of `ST2.subcriticalLaw`: with the two ends and one area sample as marks
the normalized state has the same law as with three area samples.
from: Reroot, ST2.SubcriticalSetupAll, S01.U2_4_Pullback. -/
def EndsAreSamples : Prop :=
  ∀ γ : ℝ, ST2.Subcritical γ →
    Measurable (fun h : PlaneField => (ST2.originalArea γ h).map fun x => (h, endMarks x)) ∧
    IsProbabilityMeasure (endSamples γ) ∧
    (∀ᵐ s ∂endSamples γ, ST2.DistinctMarks s.2) ∧
    AEMeasurable (ST2.subcriticalState γ) (endSamples γ) ∧
    (endSamples γ).map (ST2.subcriticalState γ) = (ST2.subcriticalLaw γ : Measure ST2.State)

example (γ : ℝ) (z : ℂ) (h : ‖z‖ ≤ 1) :
    tagMean γ z = -γ * Real.log ‖z‖ - γ * Real.log ‖z - 1‖ := by
  have : Real.posLog ‖z‖ = 0 := (Real.posLog_eq_zero_iff ‖z‖).2 (by rwa [abs_of_nonneg (norm_nonneg z)])
  simp [tagMean, this]

end CriticalFK.S33
