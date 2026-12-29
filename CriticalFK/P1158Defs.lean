import CriticalFK.P594Gaps

/-! P1158: the holes of P594, repaired. A hole is a disk which was
cut off by a step of a route and which lies in a piece outside of all blocks. Whether an address is a
hole must not depend on what the disk contains. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1158
open I01 P594

/-- The disk at address a was cut off by a step of the route of its parent: it is not the survivor
of a stopped route. -/
def Cut (x : PalmSample) (a : S12.Address) : Prop :=
  ∃ d g, finiteCaller x a = some d ∧ finiteCaller x a.dropLast = some g ∧
    ∃ e ∈ callerTrace x.2.1 g, d = detachedCaller x.2.1 g e

/-- The disk at address l was cut off by a step of a route, no request of the chart starts inside of
it, and it belongs to a piece of no block. -/
def IsHole (c : FiniteChartCode) (P : ℝ) (l : S12.Address) (w : PalmSample × MosaicMarks) : Prop :=
  Cut w.1 l ∧ ∃ d, finiteCaller w.1 l = some d ∧
    (∀ q ∈ mosaicRequests c.key.requests, ∀ e, mosaicCaller w.1 q.address = some e →
      ¬ Set.range e.disk.dart ⊆ Set.range d.disk.dart) ∧
    ∃ i p, (finiteMosaicPieces w.1 P c.key.requests w.2)[i]? = some p ∧ (∀ g ∈ c.groups, i ∉ g) ∧
      Set.range d.disk.dart ⊆ p.ownedDarts

def holeEvent (c : FiniteChartCode) (bound : ℕ) (P : ℝ) (l : S12.Address) :
    Set (PalmSample × MosaicMarks) := rawChart c bound P ∩ {w | IsHole c P l w}

def outRead (c : FiniteChartCode) (P : ℝ) (r : ∀ b, LocalReading c b) (l : S12.Address)
    (w : PalmSample × MosaicMarks) : OutRead c :=
  ((outTree P l w.1,rawLocal c P r w),
    (fun a => if l <+: a then (false,0) else (decide (IsHole c P a w),diskPerimeter a w.1)),
    diskPerimeter l w.1,sphereSize w.1 - diskSize l w.1)

/-- `P594.FreshHole` with the repaired holes. -/
def FreshHole : Prop :=
  (∀ (a : S12.Address) (x : PalmSample), diskSize a x ≤ sphereSize x) ∧
  ∀ (c : FiniteChartCode) (bound : ℕ) (P : ℝ) (r : ∀ b, LocalReading c b), 1 < P →
    (∀ b, Measurable (r b)) → ∀ l,
    (∀ w ∈ holeEvent c bound P l, ∀ a, Above a l → diskSize l w.1 ≤ diskSize a w.1) ∧
    ∀ f : OutRead c → ℕ → ℝ≥0∞, (∀ v, Measurable fun o => f o v) →
      ∫⁻ w in holeEvent c bound P l, f (outRead c P r l w) (diskSize l w.1)
          ∂(pairLaw P).prod mosaicMarkLaw =
        ∫⁻ w in holeEvent c bound P l, ∑' v : ℕ, f (outRead c P r l w) v *
          S03.volumeLaw (diskPerimeter l w.1) {(v : ℤ)} ∂(pairLaw P).prod mosaicMarkLaw

end CriticalFK.P1158
