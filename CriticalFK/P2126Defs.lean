import CriticalFK.P1192Transfer
import CriticalFK.P1688Obst

/-! P2126: the joint law of labels and coins, given one key. A label which the key does not contain is uniform on the
slots which no caller of its pool found eligible before its target; the coin of the central loop is fair. The coins of all
other loops which count are shown by the key (the side of a ring is the direction of its loop). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal BoundedContinuousFunction
namespace CriticalFK.P2126
open I01 P564 P1192

/-- Direction of the central loop. -/
def centralCoin (x : PalmSample) : Bool := ((mosaicCaller x []).map (callerDirection x.2.1)).getD false

def fairCoin : Measure Bool := seedLaw.map fun u => decide (u < 1 / 2)

/-- The slot of the old rim which a seed selects, as in `FanCaller.targetAt`. -/
def seedSlot {n : ℕ+} {M : ST1.Decorated n} (d : FanCaller M) (u : ℝ) : Option ℕ :=
  (cyclicSlot d.originalRim.length u).bind fun i => d.originalRim[i.val]?

/-- The slot t was eligible for a caller of the chart with the pool of d, whose target has a number above k. So label number k
of this pool is not t. -/
def Barred (c : FiniteChartCode) (x : PalmSample) (d : FanCaller (ST1.representative x.2.1.1.1)) (k t : ℕ) : Prop :=
  ∃ a u, MosaicRequest.sweep a .start u ∈ mosaicRequests c.key.requests ∧ ∃ d', mosaicCaller x a = some d' ∧
    d'.poolKey = d.poolKey ∧ ∃ i, targetPoolIndex x a = some i ∧ k < i ∧ t ∈ d'.eligible ∧ t ≠ d'.active

/-- The seeds which label number k of the pool born at a may have. -/
def freeSeeds (c : FiniteChartCode) (x : PalmSample) (a : S12.Address) (k : ℕ) : Set ℝ :=
  match mosaicCaller x a with
  | none => univ
  | some d => {u | ∀ t, seedSlot d u = some t → ¬ Barred c x d k t}

/-- The label which a seed gives. -/
def seedLabel (x : PalmSample) (a : S12.Address) (u : ℝ) : ℝ :=
  match mosaicCaller x a with
  | none => 0
  | some d => rimPlace d (seedSlot d u)

/-- Law of label number k of the pool born at a, given everything else. -/
def freeLaw (c : FiniteChartCode) (x : PalmSample) (a : S12.Address) (k : ℕ) : Measure ℝ :=
  (seedLaw[|freeSeeds c x a k]).map (seedLabel x a)

/-- A label of a caller of the chart which the key does not contain. -/
def Free (c : FiniteChartCode) (e : S12.Address × ℕ) : Prop := e.1 ∈ chartCallers c ∧ (e.1,e.2+1) ∉ c.key.marks

/-- At a stands a complete birth of positive perimeter. -/
def Born (x : PalmSample) (a : S12.Address) : Prop :=
  ∃ d, mosaicCaller x a = some d ∧ d.fresh = true ∧ 0 < d.disk.filling.1

/-- Every caller of the chart starts with a sweep, or it is stopped at once and nothing below it is named. The address []
is in front of every address, but the red root [0] is not below it. -/
def Started (c : FiniteChartCode) : Prop :=
  ∀ a ∈ chartCallers c, (∃ u, MosaicRequest.sweep a .start u ∈ mosaicRequests c.key.requests) ∨
    MosaicRequest.terminal a .start ∈ mosaicRequests c.key.requests ∧
      ∀ r ∈ mosaicRequests c.key.requests, a <+: r.address →
        r = .terminal a .start ∨ (∃ t u, r = .central t u) ∨ a = [] ∧ ∃ l, r.address = 0 :: l

/-- The average of a test over new labels and a new coin, all others kept. -/
def freeMean (c : FiniteChartCode) (S : Finset (S12.Address × ℕ)) (f : (S → ℝ) × Bool → ℝ) (x : PalmSample) : ℝ :=
  ∫ y, f y ∂(Measure.pi fun e : S => freeLaw c x e.1.1 e.1.2).prod fairCoin

/-- The coin of an entry. -/
def readCoin (R : EntryRead) (x : PalmSample) (P : ℝ) (m : MosaicMarks) : Bool := (R x P m).1.2.1.2

section
variable {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) (c : FiniteChartCode) (bound : ℕ) (s : ChartScales)

/-- The coin is given by the key: a constant (some v) or the coin of the central loop (none). -/
def CoinFixed (R : EntryRead) (v : Option Bool) : Prop := Surely p c bound s fun j z =>
  readCoin R (p.finite j z.1) (p.scale j) z.2 = v.getD (centralCoin (p.finite j z.1))

/-- The states at the birth of all callers of the chart converge. -/
def BirthsConverge : Prop := ∀ a ∈ chartCallers c, PointConverges p c bound s (birthPoint a)

end

/-- Limit law of the free labels and of the central coin: the free labels are independent with laws ν which have no atoms, and all but
finitely many labels of a pool are uniform; the labels in the key converge to different places. -/
structure LabelLimit {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) (c : FiniteChartCode) (bound : ℕ) (s : ChartScales)
    (place : S12.Address → ℕ → ℝ) (ν : S12.Address → ℕ → Measure ℝ) : Prop where
  prob : ∀ a k, IsProbabilityMeasure (ν a k)
  atoms : ∀ a k u, ν a k {u} = 0
  range : ∀ a k, ν a k (Icc 0 1)ᶜ = 0
  usual : ∀ a, ∀ᶠ k in atTop, ν a k = seedLaw
  apart : ∀ a, PoolLives p c bound s a → ∀ k l, (a,k+1) ∈ c.key.marks → (a,l+1) ∈ c.key.marks → place a k = place a l → k = l
  marked : ∀ a, PoolLives p c bound s a → ∀ k, (a,k+1) ∈ c.key.marks → ∀ ε : ℝ, 0 < ε →
    Surely p c bound s fun j z => |poolLabel (p.finite j z.1) a k - place a k| < ε
  free : ∀ κ, AlongKeys p c bound s κ → ∀ S : Finset (S12.Address × ℕ), (∀ e ∈ S, PoolLives p c bound s e.1 ∧ (e.1,e.2+1) ∉ c.key.marks) →
    ∀ f : ((S → ℝ) × Bool) →ᵇ ℝ, Tendsto (fun j => ∫ z, f (fun e => poolLabel (p.finite j z.1) e.1.1 e.1.2,centralCoin (p.finite j z.1))
      ∂givenKey p c bound j (κ j)) atTop (𝓝 (∫ y, f y ∂(Measure.pi fun e : S => ν e.1.1 e.1.2).prod fairCoin))

end CriticalFK.P2126
