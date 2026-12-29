import CriticalFK.I01DefsSegments
import CriticalFK.S20DefsObservations

/-! The contradiction experiment of Section 11. The balanced disk is the
same S19 disk, and only its stopped continuation is augmented by iid raw
moves. Bad times always refer to its actual geometric segment. -/
noncomputable section
open Set MeasureTheory Filter
open scoped Classical ENNReal BigOperators
namespace CriticalFK.I01

/-- Only finite coin and augmentation prefixes are read, so the completion
carrier is countable despite the infinite tapes used by the original reader. -/
abbrev FiniteBalancedSample := Σ p : ℕ,
  (S03.Disk p × List Bool) × List S08.RawMove

instance : MeasurableSpace FiniteBalancedSample := ⊤
instance : DiscreteMeasurableSpace FiniteBalancedSample := ⟨fun _ => trivial⟩

def FiniteBalancedSample.disk (z : FiniteBalancedSample) :
    S03.Disk z.1 × (ℕ → Bool) :=
  (z.2.1.1, fun i => z.2.1.2[i]?.getD false)

def FiniteBalancedSample.code (z : FiniteBalancedSample) : F14.DiskCode :=
  diskCode z.disk.1 z.disk.2

def FiniteBalancedSample.word (z : FiniteBalancedSample) : F14.Word :=
  (S19.balancedSegment z.code).word

/-- The first unexecuted raw move is indexed zero in the independent tail. -/
def FiniteBalancedSample.increment (z : FiniteBalancedSample) (i : ℕ) : S08.RawMove :=
  match z.word[i]? with
  | some a => S08.forgetStep a
  | none => z.2.2[i-z.word.length]?.getD (.left,0)

def FiniteBalancedSample.path (z : FiniteBalancedSample) : S20.IntegerPath :=
  fun t a => ∑ i ∈ Finset.range t.toNat,
    if (z.increment i).1 = (if a = 0 then .left else .right)
    then (z.increment i).2 else 0

def finiteBalancedLaw (p : ℕ) : Measure FiniteBalancedSample :=
  ((diskLaw p).prod (S08.rawWordLaw S03.cStar S03.f S03.gTilde
    (F14.segmentBudget p))).map fun z =>
      ⟨p, (z.1.1, List.ofFn (fun i : Fin (S03.diskLoops z.1.1) => z.1.2 i)),
        List.ofFn z.2⟩

/-- `red` is the colour of the boundary; the price 1 stands for the unread distance. -/
def finiteBalancedGeometry (red : Bool) (z : FiniteBalancedSample) :=
  Coloured.drawing red 1 z.1 z.disk

/-- A deterministic interval of width T exp(-N), selected in the failure
argument. Selection is before the biased tuple of bad bases is sampled. -/
def mainCandidates (c : S20.ScaleParameters) (s : S20.LargeParameters)
    (interval : ℕ) : Finset ℤ :=
  ((Finset.range (F14.segmentBudget s.p + 1)).filter fun t =>
    t % S19.gridSpacing s.T c.exponents.b s.N = 0 ∧
    s.T * Real.exp (-c.exponents.a * s.N) < (t : ℝ) ∧
    (t : ℝ) < s.T * (1 - Real.exp (-c.exponents.a * s.N)) ∧
    (interval : ℝ) * S19.timeWidth s.T s.N ≤ (t : ℝ) ∧
    (t : ℝ) < ((interval : ℝ)+1) * S19.timeWidth s.T s.N).image Int.ofNat

def mainBad (c : S20.ScaleParameters) (buffers : S19.Buffers)
    (s : S20.LargeParameters) (interval : ℕ) (z : FiniteBalancedSample) : Finset ℤ :=
  let bad := S19.badTimes (finiteBalancedGeometry buffers.red z) c.exponents buffers
    (S18.scale A s.pStar) s.T s.k s.N
  (bad.image Int.ofNat) ∩ mainCandidates c s interval

/-- All fields of the owner adapter are now actual readers of one finite
sample. The interval and large parameters are deterministic proof parameters. -/
def mainExperiment (c : S20.ScaleParameters) (buffers : S19.Buffers)
    (s : ℕ → S20.LargeParameters) (interval : ℕ → ℕ) :
    S20.MainExperiment FiniteBalancedSample where
  original n := finiteBalancedLaw (s n).p
  path _ := FiniteBalancedSample.path
  bad n := mainBad c buffers (s n) (interval n)
  candidates n := mainCandidates c (s n) (interval n)
  parameters := s

/-- This is the explicit contradiction hypothesis, not an axiom about FK.
Its extraction from failure of P11.13 is a separate closed implication. -/
def PersistentFailure (c : S20.ScaleParameters) (buffers : S19.Buffers)
    (s : ℕ → S20.LargeParameters) (interval : ℕ → ℕ) : Prop :=
  ∀ n, ENNReal.ofReal (Real.exp (-c.failureExponent * (s n).N)) ≤
    finiteBalancedLaw (s n).p
      (S20.liftEvent c (mainExperiment c buffers s interval) n)

theorem mainBad_candidates (c : S20.ScaleParameters) (buffers : S19.Buffers)
    (s : S20.LargeParameters) (interval : ℕ) (z : FiniteBalancedSample) :
    mainBad c buffers s interval z ⊆ mainCandidates c s interval :=
  Finset.inter_subset_right

theorem mainExperiment_path (c : S20.ScaleParameters) (buffers : S19.Buffers)
    (s : ℕ → S20.LargeParameters) (interval : ℕ → ℕ) (n : ℕ)
    (z : FiniteBalancedSample) :
    (mainExperiment c buffers s interval).path n z = z.path := rfl

end CriticalFK.I01
