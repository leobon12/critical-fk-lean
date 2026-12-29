import CriticalFK.P563Plan
import CriticalFK.P562Scales

/-! P1302: `P563.Gap6` needs marks which are not used on two axes. The missing clause
(`MarksSeparate`, syntax of the requests and the ranks only), and the statement with it. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P1302
open I01

/-- The cuts of a request. -/
def times : MosaicRequest → List MosaicTime
  | .sweep _ t u | .chunk _ _ t u | .central t u => [t,u]
  | .terminal _ t => [t]
  | _ => []

/-- The axis which a request cuts: the clock of its caller, one designated ring
(named by caller, cutoff and rank), or the central ring. -/
def markAxis (rank : ℕ) : MosaicRequest → ℕ × S12.Address × ℚ × ℕ
  | .sweep a _ _ | .terminal a _ => (0,a,0,0)
  | .chunk a ε _ _ => (1,a,ε,rank)
  | .central _ _ => (2,[],0,0)
  | _ => (3,[],0,0)

/-- One neutral mark cuts one axis, at one place. Otherwise two durations (or two ring
ratios) of one chart are the same number, and the chart law is singular. -/
def MarksSeparate (q : MosaicRequests) (m : MosaicMarks) : Prop :=
  ∀ i j : ℕ, ∀ a b : MosaicRequest, q[i]? = some a → q[j]? = some b →
    ∀ (lo hi lo' hi' : ℚ) (k : ℕ),
      MosaicTime.mark lo hi k ∈ times a → MosaicTime.mark lo' hi' k ∈ times b →
      lo = lo' ∧ hi = hi' ∧ markAxis (m.2[i]?.getD 0) a = markAxis (m.2[j]?.getD 0) b

/-- The repaired marks: the third clause is new. -/
def marksHaveShape' (q : MosaicRequests) (m : MosaicMarks) : Prop :=
  m.2.length = q.length ∧ (∀ i : ℕ, ∀ a : MosaicRequest, q[i]? = some a →
    a.isJump = false → m.2[i]? = some 0) ∧ MarksSeparate q m

/-- The clause reads the ranks only, so the measurability proofs of P532, P551 stay. -/
theorem marksSeparate_ranks (q : MosaicRequests) (m : MosaicMarks) (u : Seeds) :
    MarksSeparate q m ↔ MarksSeparate q (u,m.2) := Iff.rfl

/-- The chart measure of size j without the charts which use a mark twice. -/
def separateMeasure {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω)
    (c : FiniteChartCode) (bound j : ℕ) : Measure (Ω × MosaicMarks) :=
  (finiteChartMeasure p c bound j).restrict
    {z | MarksSeparate (mosaicRequests c.key.requests) z.2}

/-- `P563.Gap6` for the present definitions, with the new clause as a restriction. After
the repair of `marksHaveShape` it is `P563.Gap6` itself (the restriction is then void). -/
def Gap6_repaired : Prop :=
  OnComparisons fun p F c bound _ => (∀ j, 1 < p.scale j) →
    ∀ ε : ℝ, 0 < ε → ∃ m : ℕ, ∀ᶠ j in atTop,
      let A := (separateMeasure p c bound j).map fun z => recordOf c (p.scale j) (F j c)
        (finiteKey p c j z, fun b => actualBlockSeeds c b (p.finite j z.1) (p.scale j) z.2)
      (∫⁻ e, 1 - min 1 (((m : ℝ≥0∞) + 1) /
        A.rnDeriv (completedRecordLaw c (p.scale j) (F j c)) e) ∂A) ≤ ENNReal.ofReal ε

end CriticalFK.P1302
