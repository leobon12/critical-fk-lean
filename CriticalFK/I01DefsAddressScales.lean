import CriticalFK.I01DefsMainExperiment
import CriticalFK.S21DefsWitness

noncomputable section
open MeasureTheory Filter Topology
namespace CriticalFK.I01

/-- The Section 11 scale sequence uses exactly the balanced-segment budget
and deterministic parameters of the actual failure experiment. -/
def addressScales (c : S20.ScaleParameters) (s : ℕ → S20.LargeParameters) :
    S21.ScaleSequence where
  exponent := c.exponents
  xi := c.xi
  C := c.bandConstant
  pStar n := (s n).pStar
  p n := (s n).p
  k n := (s n).k
  N n := (s n).N
  T n := (s n).T

@[simp] theorem addressScales_scale (c : S20.ScaleParameters)
    (s : ℕ → S20.LargeParameters) (n : ℕ) :
    (addressScales c s).scale c.shellRatio n = S20.shellScales c (s n) := rfl

/-- Counting uses natural original times. The change of index is made only
after intersecting with the nonnegative main-candidate grid. -/
def mainBadNat (c : S20.ScaleParameters) (buffers : S19.Buffers)
    (s : S20.LargeParameters) (interval : ℕ) (z : FiniteBalancedSample) : Finset ℕ :=
  (mainBad c buffers s interval z).image Int.toNat

def mainNaturalLift (c : S20.ScaleParameters) (buffers : S19.Buffers)
    (s : ℕ → S20.LargeParameters) (interval : ℕ → ℕ) (n : ℕ) :
    Measure (FiniteBalancedSample × (Fin c.moment → ℕ)) :=
  S20.badAddressLift (finiteBalancedLaw (s n).p)
    (S20.liftEvent c (mainExperiment c buffers s interval) n)
    (mainBadNat c buffers (s n) (interval n)) c.moment

end CriticalFK.I01
