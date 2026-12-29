import CriticalFK.P2243Panel
import CriticalFK.P1404Resample
import CriticalFK.P2243Shift
import CriticalFK.P1920Side

/-! P2243, Way B: the law of the new private tapes, typed. `Blind`: a good chart does not see where the first outer triangle of the central ring stands. `HeadEven`: so all heads 0, …, r have the
same mass. `Mean`: the mean of the shifted uniform laws is uniform. `OneBlock`: only one block shows the head. Together (`P2243Fresh`): raw key and new tapes are independent, exactly. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P2243
open I01 S03 P659 S48 P1404

/-- Two maps with the same two disks at the central ring, the same runs, the same tapes on the two sides and the same direction of the marked loop: the ring words may differ within the first run only. -/
structure Swap (x y : PalmSample) : Prop where
  bit : x.2.2.2 = false ∧ y.2.2.2 = false
  disks : ∀ s, codeDisk (readCode y) s = codeDisk (readCode x) s
  runs : P1596.wordRuns (readCode y).2.1 = P1596.wordRuns (readCode x).2.1
  tapes : P1920.tapes P505.ring_law y = P1920.tapes P505.ring_law x
  coin : physicalDirection y.2.1 y.2.2 = physicalDirection x.2.1 x.2.2
  size : ∀ s, 0 < (codeDisk (readCode x) s).1

/-- The first run of the central ring. -/
def ringRun (x : PalmSample) : ℕ := (P1596.wordRuns (readCode x).2.1).headD 0

/-- Good charts and their raw keys are blind for `Swap`. -/
def Blind : Prop := ∀ c : FiniteChartCode, c.Separable → ∀ (P : ℝ) (m : MosaicMarks) (x y : PalmSample), Swap x y → Good c P x m →
  Good c P y m ∧ rawChartKey c y P m = rawChartKey c x P m

/-- For an event which is blind for `Swap` all heads have the same mass. -/
def HeadEven : Prop := ∀ P : ℝ, 0 < P → ∀ E : Set PalmSample, MeasurableSet E → (∀ x y, Swap x y → x ∈ E → y ∈ E) → ∀ r a a' : ℕ, a ≤ r → a' ≤ r →
  pairLaw P (E ∩ {x | ringRun x = r ∧ panelHead x = a}) = pairLaw P (E ∩ {x | ringRun x = r ∧ panelHead x = a'})

/-- Only one block holds the slice which begins at the marked link; its first run is the first run of the central ring, and the ring is not empty. -/
def OneBlock : Prop := ∀ c : FiniteChartCode, c.Separable → ∀ (x : PalmSample) (P : ℝ) (m : MosaicMarks), x.2.2.2 = false → c.Realized x P m →
  ∀ (b : Fin c.blocks) (n : ℕ), headSlot c b = some n → (∀ b' n', headSlot c b' = some n' → b' = b) ∧
    firstRun (actualBlockAtom c b x P m) n = ringRun x ∧ 0 < palmBlue x

/-- The new tapes of a chart. -/
def shownTapes (c : FiniteChartCode) (P : ℝ) (z : PalmSample × MosaicMarks) : Fin c.blocks → BlockSeeds := fun b => shownSeeds c b z.1 P z.2

/-- `P1404.slice` for the new tapes: raw key and tapes are independent on the good charts. -/
def ShownSlice : Prop := ∀ c : FiniteChartCode, c.Separable → Stable c → ∀ P : ℝ, 0 < P → ∀ (m : MosaicMarks) (K : Set (RawChartKey c)) (S : Set (Fin c.blocks → BlockSeeds)),
  MeasurableSet S → pairLaw P {x | (Good c P x m ∧ rawChartKey c x P m ∈ K) ∧ shownTapes c P (x,m) ∈ S} =
    pairLaw P {x | Good c P x m ∧ rawChartKey c x P m ∈ K} * (Measure.pi fun _ : Fin c.blocks => blockSeedsLaw) S

end CriticalFK.P2243
