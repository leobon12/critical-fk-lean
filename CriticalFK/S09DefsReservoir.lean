import CriticalFK.S09DefsCouplings
import CriticalFK.S03DefsKernels

noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal Classical
namespace CriticalFK.S09

/-- A birth-selected fresh filling. Its outside data do not contain its
interior; the same code works for the opposite-side reservoir. -/
def outsideFillings {O : Type*} [MeasurableSpace O] (ρ : Measure O) (p : O → ℕ) :
    Measure (O × (Σ k, S03.Disk k)) :=
  ρ.bind (fun o => (S03.criticalDisk (p o)).map (fun D => (o, ⟨p o, D⟩)))

def outsideTotal {O : Type*} (N : O → ℕ) (x : O × (Σ k, S03.Disk k)) : ℕ :=
  N x.1 + S03.diskVolume x.2.2

def outsideDensity {O : Type*} (n : ℕ) (p N : O → ℕ) (o : O) : ℝ≥0∞ :=
  (n : ℝ≥0∞) * S03.volumeLaw (p o) {2 * (n : ℤ) - N o}

/-- Printed base b_n(k,l), before multiplication by the exact-size indicator.
The normalized partition function already includes X^(2n). -/
def basePairWeight (n k l : ℕ) : ℝ :=
  4 / (k + l : ℕ) * S03.ringKernel k l * S03.f k * S03.f l / S03.normalizedZ n

def baseMixture {E : Type*} [MeasurableSpace E] (a b : ℝ)
    (Q : ℕ → ℕ → ℕ → Measure E) (n : ℕ) : Measure E :=
  Measure.sum (fun k => Measure.sum (fun l =>
    if S03.scaleWindow a b n k then ENNReal.ofReal (basePairWeight n k l) • Q n k l
    else 0))

def perimeterMixture {E : Type*} [MeasurableSpace E]
    (a b : ℝ) (Q : ℝ → Measure E) : Measure E :=
  ((volume.restrict (Icc a b)).withDensity
    (fun s => ENNReal.ofReal ((1 / (2 * Real.pi ^ 2)) * s ^ (-5 : ℤ)))).bind Q

example {O : Type*} (N : O → ℕ) (o : O) :
    outsideTotal N (o, ⟨0, S03.pointDisk⟩) = N o := by
  simp [outsideTotal, S03.diskVolume, S03.pointDisk]

example (n k l : ℕ) : basePairWeight n k l =
    4 / (k + l : ℕ) * S03.ringKernel k l * S03.f k * S03.f l / S03.normalizedZ n := rfl

end CriticalFK.S09
