import CriticalFK.ST2Sobolev
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! S16-owned readers, pp. 150–151. The observation space retains its supplied
sigma algebra: measures are unnormalized and imaginary fields retain their
owner's periodic quotient. No field or chaos is defined a second time. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical
namespace CriticalFK.S16

/-- A Borel reconstruction on the specified law, with one common null set. -/
def HasReader {Ω O H : Type*} [MeasurableSpace Ω] [MeasurableSpace O]
    [MeasurableSpace H] (P : Measure Ω) (observable : Ω → O) (field : Ω → H) : Prop :=
  ∃ r : O → H, Measurable r ∧ ∀ᵐ ω ∂P, r (observable ω) = field ω

/-- Chosen measurable reader if one exists; an explicit default otherwise.
The reconstruction theorem, not this definition, certifies the first branch. -/
def reader {Ω O H : Type*} [MeasurableSpace Ω] [MeasurableSpace O]
    [MeasurableSpace H] [Inhabited H] (P : Measure Ω)
    (observable : Ω → O) (field : Ω → H) : O → H :=
  if h : HasReader P observable field then h.choose else fun _ => default

/-- The additive renormalization uses the derivative-chaos normalization. -/
def massCenter {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (M : Ω → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ ω, Real.log (M ω) ∂P

/-- Total even at zero/infinite masses; the positivity/finiteness event is a
separate assertion. At valid masses this is exactly the p. 151 formula. -/
def logBallReader (μ : Measure ℂ) (m₀ η : ℝ) (x : ℂ) : ℝ :=
  (1 / 2 : ℝ) * Real.log ((μ (Metric.ball x (η / 4))).toReal) +
    2 * Real.log (1 / η) - m₀

def testedLogBallReader (μ : Measure ℂ) (m₀ η : ℝ) (φ : ℂ → ℝ) : ℝ :=
  ∫ x, φ x * logBallReader μ m₀ η x

/-- Actual finite-point determination in the owner's round H^{-1} space.
Agreement is tested off the unknown finite exceptional set. -/
def AgreeOff (E : Set ℂ) (H K : CriticalFK.ST2.HMinusOne) : Prop :=
  ∀ φ : IGBlueprint.PlaneTest, Disjoint (tsupport (fun z => φ z)) E →
    H (CriticalFK.ST2.hOneTest φ) = K (CriticalFK.ST2.hOneTest φ)

/-- Local readers see only restriction to an open field patch. -/
def IsLocalReader {F O : Type*} [MeasurableSpace F] [MeasurableSpace O]
    {L : Type*} [MeasurableSpace L] (restriction : F → L) (read : F → O) : Prop :=
  ∃ r : L → O, Measurable r ∧ read = r ∘ restriction

example {Ω H : Type*} [MeasurableSpace Ω] [MeasurableSpace H]
    (P : Measure Ω) (h : Ω → H) : HasReader P h h :=
  ⟨id, measurable_id, Filter.Eventually.of_forall (fun _ => rfl)⟩

lemma reader_spec {Ω O H : Type*} [MeasurableSpace Ω] [MeasurableSpace O]
    [MeasurableSpace H] [Inhabited H] {P : Measure Ω}
    {o : Ω → O} {h : Ω → H} (hr : HasReader P o h) :
    Measurable (reader P o h) ∧ ∀ᵐ ω ∂P, reader P o h (o ω) = h ω := by
  simpa only [reader, dif_pos hr] using hr.choose_spec

example {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) :
    massCenter P (fun _ => 1) = 0 := by simp [massCenter]

end CriticalFK.S16
