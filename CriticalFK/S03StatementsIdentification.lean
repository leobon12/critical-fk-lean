import CriticalFK.S03DefsAnalytic
import CriticalFK.F10Definitions

noncomputable section
open Real MeasureTheory
open scoped ENNReal
namespace CriticalFK.S03

/-- Supplemental identification, p.29. The explicit DSHPW integral enumerates
THE occurrence disks, including odd perimeters and the negative spectral part.
from: U3_criticalDisk, E3_4, U3_endpoint (or the exact X-DSHPW formula). -/
def critical_integral_formula : Prop := ∀ p : ℕ,
  f p = 2*∫ u in (0:ℝ)..1,
    u*(1-π*u/2)^p*log ((1+sqrt (1-u^2))/u)

/-- Supplemental F10 takeover. The old finite-depth peeling approximants are
identified with the actual combinatorial sum; they are not a second assumed
notion of Boltzmann disk. from: E3_3 and occurrence inverse gluing. -/
def F10_diskCoeff_identification : Prop := ∀ p : ℕ,
  F10.diskCoeff p = ENNReal.ofReal (cStar^(-(p:ℤ))) * diskPartition p X

/-- Supplemental density law, pp.27,31–34. Positive s is necessary: d_0 is zero.
from: elementary change of variables from a unit exponential random variable. -/
def inverseExponential_probability : Prop := ∀ s : ℝ, 0 < s →
  IsProbabilityMeasure (inverseExponentialLaw s) ∧
  exponentialLaw.map (fun u : ℝ => s^2/u) = inverseExponentialLaw s
end CriticalFK.S03
