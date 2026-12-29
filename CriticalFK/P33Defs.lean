import CriticalFK.S12DefsFourier

/-! # P33: the walk with logarithmic Cauchy tails, pp. 72-73, 113, 124, 183, 205

`w d` is the weight of the increment `d` on ONE side, as in (5.1); the total
mass of one side is `1/2` and a step chooses its side fairly. Everything is
stated for an arbitrary weight in the class `LogTail`. For the weights
`S08.sideWeight S03.cStar S03.f S03.gTilde` of the paper all laws below are,
by definition, those of `S08DefsLaws` and `S12DefsBridges`.
The two coordinates are not independent at a finite number of steps. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal BigOperators Classical
namespace CriticalFK.P33

/-- The class of step weights in (5.1): fair total mass `1/2` on each side,
both tails equivalent to `log k / (π² k²)`, bounded symmetric truncated mean.
There is no absolute first moment. The walk has no period: the tails make all
large atoms positive. -/
structure LogTail (w : ℤ → ℝ) : Prop where
  nonneg : ∀ d, 0 ≤ w d
  total : HasSum w (1 / 2)
  right : Tendsto (fun k : ℕ => w k / (Real.log k / (Real.pi ^ 2 * (k : ℝ) ^ 2)))
    atTop (𝓝 1)
  left : Tendsto (fun k : ℕ => w (-(k : ℤ)) / (Real.log k / (Real.pi ^ 2 * (k : ℝ) ^ 2)))
    atTop (𝓝 1)
  drift : ∃ C : ℝ, ∀ K : ℕ, |∑ d ∈ Finset.Icc (-(K : ℤ)) (K : ℤ), (d : ℝ) * w d| ≤ C

/-- One step: the side together with the signed increment. -/
def moveLaw (w : ℤ → ℝ) : Measure S08.RawMove :=
  Measure.sum (fun a : S08.RawMove => ENNReal.ofReal (w a.2) • Measure.dirac a)

def wordLaw (w : ℤ → ℝ) (n : ℕ) : Measure (Fin n → S08.RawMove) :=
  Measure.pi (fun _ => moveLaw w)

/-- Mass of the two-coordinate displacement `z` after `n` steps. -/
def endMass (w : ℤ → ℝ) (n : ℕ) (z : S12.IntegerEndpoint) : ℝ :=
  (wordLaw w n {v | S12.integerEndpoint v = z}).toReal

/-- The signed one-coordinate step law `2 w` of p. 205. -/
def signedLaw (w : ℤ → ℝ) : Measure ℤ :=
  Measure.sum (fun d : ℤ => ENNReal.ofReal (2 * w d) • Measure.dirac d)

/-- Mass of the displacement `k` after `n` signed one-coordinate moves. -/
def signedMass (w : ℤ → ℝ) (n : ℕ) (k : ℤ) : ℝ :=
  (Measure.pi (fun _ : Fin n => signedLaw w) {v | ∑ i, v i = k}).toReal

/-- `n` steps measured in the clock `m_P = (π²/2) P / log P`. -/
def duration (P : ℝ) (n : ℕ) : ℝ := n / F05.peelingTime P

/-- The word conditioned on its displacement; zero if that is impossible. -/
def wordBridge (w : ℤ → ℝ) (n : ℕ) (z : S12.IntegerEndpoint) :
    Measure (Fin n → S08.RawMove) :=
  S12.normalizeRestriction (wordLaw w n) {v | S12.integerEndpoint v = z}

/-- The conditioned path in units of `P`, with time rescaled to `[0,1]`. -/
def pathBridge (w : ℤ → ℝ) (P t : ℝ) (z : S12.IntegerEndpoint) : Measure S12.SidePath :=
  (wordBridge w (S12.stepCount P t) z).map (S12.unitWordPath P)

/-- Density of the first `m` steps of the walk conditioned on its displacement
`z` after `n` steps; `y` is the displacement of these `m` steps. -/
def prefixLikelihood (w : ℤ → ℝ) (m n : ℕ) (z y : S12.IntegerEndpoint) : ℝ :=
  endMass w (n - m) (z - y) / endMass w n z

def takePrefix {m n : ℕ} (h : m ≤ n) (v : Fin n → S08.RawMove) : Fin m → S08.RawMove :=
  fun i => v (Fin.castLE h i)

example (c : ℝ) (f g : ℕ → ℝ) : S08.rawMoveLaw c f g = moveLaw (S08.sideWeight c f g) := rfl
example (n : ℕ) : S08.rawWordLaw S03.cStar S03.f S03.gTilde n =
    wordLaw (S08.sideWeight S03.cStar S03.f S03.gTilde) n := rfl
example (P t : ℝ) (z : S12.IntegerEndpoint) : S12.endpointBridge P t z =
    pathBridge (S08.sideWeight S03.cStar S03.f S03.gTilde) P t z := rfl

end CriticalFK.P33
