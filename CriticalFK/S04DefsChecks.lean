import CriticalFK.S04DefsChartInverse
import CriticalFK.S04DefsBoundaryDerivative
import CriticalFK.S03DefsUnits
import MoT.Anc3Test

/-! Compiled extreme-case and nonvacuity checks. Analytic probability
claims remain propositions; these checks exercise the definitions only. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal Classical
namespace CriticalFK.S04

/-- A real same-side collar exists: the identity on the upper half-plane. -/
def identityCollar (U : Window) (I : Set ℝ) (hI : FlatEdge U I) : Collar U U I I where
  map := id
  inv := id
  edge := id
  extension := univ
  extension_open := isOpen_univ
  extension_contains := subset_univ _
  analytic := fun _ _ => analyticAt_id
  injective := injOn_id _
  inverse := fun _ _ => rfl
  inverse_analytic := fun _ _ => analyticAt_id
  edge_chart := edgeChart_id hI
  edge_values := fun _ _ => rfl
  edge_derivative := by intro x hx; simp

example : Nonempty (Collar hWin hWin univ univ) :=
  ⟨identityCollar hWin univ (flatEdge_half isOpen_univ)⟩
example : Nonempty DiskAut := ⟨autIdentity⟩
example : Nonempty DiskState := ⟨(0, 0, 0)⟩
example : Subcritical (7/4) := by
  constructor
  · apply (Real.sqrt_lt (by norm_num : (0:ℝ) ≤ 8/3) (by norm_num : (0:ℝ) ≤ 7/4)).2
    norm_num
  · norm_num
example : ¬Subcritical 2 := by simp [Subcritical]
example : drift 2 = 0 := by norm_num [drift, Q, QuantumZipper.Qc]
example : exponent 2 = 0 := by norm_num [exponent, drift, Q, QuantumZipper.Qc]
example (V : ℝ≥0∞) (s : ℝ) : perimeterShift 2 s V = Real.log (s/V.toReal) := by
  norm_num [perimeterShift]
example : (ordinaryDiskStrip 1 1) = (diskAt 1 2 1).map (chg 1 quantumStrip Complex.exp) := rfl
example : (ordinaryDiskUnitChart 1 1) = (diskAt 1 2 1).map (chg 1 dWin uncayley) := rfl
example : (stripNoiseLaw univ) = 1 := by
  unfold stripNoiseLaw
  exact measure_univ
example : initialDiskLaw 1 1 = (diskTilt 1).map (initialDiskField 1 1) := rfl
example : initialAreaLaw 1 1 = (ordinaryDiskStrip 1 1).map
    (fun h => (CriticalFK.S01.normalizedChaos 1 h univ).toReal) := by
  norm_num [initialAreaLaw, gap]
example (γ : ℝ) (h : ¬∃ b, BoundaryScaleSpec γ b) : boundaryScaleBelow γ = 1 := by
  simp [boundaryScaleBelow, h]
example : boundaryScale 2 = boundaryScaleCritical := by simp [boundaryScale]
example (h : StripField) : stripAreaBelow 1 h = (ENNReal.ofReal 2)⁻¹ • qArea 1 h := by
  norm_num [CriticalFK.S01.normalizedChaos]
example (h : HField) : boundaryBelow 1 univ h = edgeLen 1 univ h := by
  norm_num [boundaryBelow, gap]
example (h : StripField) : stripAreaCritical h = CriticalFK.S01.criticalChaos h := rfl
example (h : StripField) : stripLength 2 h = ENNReal.ofReal boundaryScaleCritical • stripBoundaryCritical h := by
  simp [stripLength, boundaryScale, stripLengthInitial]
example (s : ℝ) : criticalDisk s = stripNoiseLaw.map (fun ω => diskState 2 (diskField 2 s ω)) := by
  simp [criticalDisk, diskLaw, shapeLaw]
example (x : ℂ) : (arcMeasure (0 : Measure ℂ) x x) = 0 := by simp [arcMeasure]
example (x : ℂ) : initialArc x 0 = {z | z ∈ boundaryCircle ∧ turn x z < 0} := rfl
example : (0 : ℂ) ∉ boundaryCircle := by simp [boundaryCircle]
example : (-1 : ℂ) ∈ boundaryCircle ∧ (1 : ℂ) ∈ boundaryCircle := by norm_num [boundaryCircle]
example (γ s t : ℝ) : prescribedTargetLaw γ s t = (sampledRootLaw γ s).map
    (fun p => (p, boundaryLabel p.1.2.2 p.2 t)) := rfl
example (γ s : ℝ) (t : ℕ → ℝ) : labelledDiskLaw γ s t = (diskLaw γ s).map (labelState t) := rfl
example (s : ℝ) : diskHalfLaw 2 s = stripNoiseLaw.map
    (fun ω => chg 2 hWin Complex.log (diskField 2 s ω)) := by simp [diskHalfLaw, shapeLaw]
example : InnerInterval 0 2 (-1) 1 := by norm_num [InnerInterval]
example (x r : ℝ) : mixedLaw x r = (gffLaw (ballW x r) (fun _ => 0)).map
    (S03F1.evenFld (halfBallW x r)) := rfl
example : pinnedLaw = gaussField ⊤ pinnedKernel := rfl
example (t x : ℝ) : gaussianTilt 0 t x = pinnedLaw := by simp [gaussianTilt]
example : testInterval.Nonempty := by exact ⟨0, by norm_num [testInterval]⟩
example : testInterval ⊆ enlargedInterval := by
  intro x hx
  simp only [testInterval, enlargedInterval, mem_Icc] at *
  constructor <;> linarith [hx.1, hx.2]
example (h : PlaneField) (y : ℝ) : h ∈ barrier y ↔
    ∀ n : ℕ, 1 ≤ n → ∀ x ∈ enlargedInterval, semicircleAverage h n x ≤ 2*n+y := Iff.rfl
example : (Complex.I : ℂ) ∈ whitneyCell 0 0 := by norm_num [whitneyCell]
example : (0 : ℂ) ∉ whitneyCell 0 0 := by norm_num [whitneyCell]
example (h : PlaneField) : halfAreaBelow 1 h = (ENNReal.ofReal 2)⁻¹ • qArea 1 (restrictField hWin h) := by
  norm_num [halfAreaBelow, CriticalFK.S01.normalizedChaos]
example (h : HField) (η N L : ℝ) : smoothingAverage η h (fun _ => 0) N = 0 ∧
    smoothingBand η h (fun _ => 0) N L = 0 := by simp [smoothingAverage, smoothingBand]
example (z : ℂ) : autMap autIdentity z = z := by simp [autMap, autIdentity]
example (z : ℂ) : autInv autIdentity z = z := by simp [autInv, autIdentity]
example (U : Window) (I : Set ℝ) (hI : FlatEdge U I) (h : Fld U) :
    kernelError (identityCollar U I hI) h 0 0 =
      h (transportedKernel (identityCollar U I hI) 0 0) - h (asTest U (atScale edgeBump 0 0)) := by
  simp [kernelError, identityCollar]

/-- The critical density is the same object as the S03 area density. -/
theorem areaDensity_one (s v : ℝ) : areaDensity 1 s v = ENNReal.ofReal (CriticalFK.S03.d s v) := by
  by_cases hv : 0 < v
  · simp only [areaDensity, CriticalFK.S03.d, if_pos hv, Real.Gamma_one]
    congr 1
    norm_num
    exact (div_eq_mul_inv _ _).symm
  · simp [areaDensity, CriticalFK.S03.d, hv]

theorem diskAreaLaw_one (s : ℝ) : diskAreaLaw 1 s = CriticalFK.S03.inverseExponentialLaw s := by
  unfold diskAreaLaw CriticalFK.S03.inverseExponentialLaw
  congr 1
  funext v
  exact areaDensity_one s v

end CriticalFK.S04
