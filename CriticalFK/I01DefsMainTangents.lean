import CriticalFK.I01DefsMainExperiment
import CriticalFK.S20DefsPassageData

/-! Joint main tangent limits of the actual biased balanced-disk experiment.
The entire integer shift array is retained. Helper observations are separate
physical coordinates and are not replaced by independent tangent samples. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.I01

abbrev MainTangentArray (d : ℕ) := ℤ → Fin d → S20.TangentRecord

def mainShiftLaw (c : S20.ScaleParameters) (buffers : S19.Buffers)
    (s : ℕ → S20.LargeParameters) (interval : ℕ → ℕ) (n : ℕ) :
    Measure (MainTangentArray c.moment) :=
  (S20.typicalLaw c (mainExperiment c buffers s interval) n).map
    (S20.shiftedTangentReading c (mainExperiment c buffers s interval) n)

/-- This predicate says only convergence of the actual finite observations.
Stationarity, core dichotomy and absolute continuity are later conclusions. -/
def IsMainTangentExtraction (c : S20.ScaleParameters) (buffers : S19.Buffers)
    (s : ℕ → S20.LargeParameters) (interval φ : ℕ → ℕ)
    (μ : Measure (MainTangentArray c.moment)) : Prop :=
  StrictMono φ ∧ IsProbabilityMeasure μ ∧
    S03.WeakLimit (fun n => mainShiftLaw c buffers s interval (φ n)) μ

def mainTangentLaw {d : ℕ} (μ : Measure (MainTangentArray d)) (h : ℤ)
    (a : Fin d) : Measure S20.TangentRecord := μ.map (fun w => w h a)

def mainTangentWindowLaw {d : ℕ} (μ : Measure (MainTangentArray d))
    (h : ℤ) (a : Fin d) (j : ℕ) (M : ℝ) : Measure S20.WindowObservation :=
  ((mainTangentLaw μ h a).restrict
    {w | S20.FiniteCore w ∧ S20.boundedPositions w j M}).map
      (fun w => S20.localWindow w j)

end CriticalFK.I01
