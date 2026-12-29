import CriticalFK.P872Charts
import CriticalFK.P872Repair
import CriticalFK.P873Bundle

/-! P872: notions of the outline. A chart serves ONE caller: small pieces which cover its disk
up to its designated children (`P873.ChartAt`). `StepChart` says the same in terms of step
numbers only. `CutsStabilize` is what the convergence of one node gives. All statements hold for
all interior values of the neutral marks. Different charts have different marks (`P873.Block.Marks`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P872
open I01 P873

/-- All neutral marks are interior. -/
def InteriorSeeds (u : Seeds) : Prop := ∀ k, u (4, [], k) ∈ Ioo (0 : ℝ) 1

/-- One cut of the time axis of a caller: a neutral time or a designated jump. -/
inductive Cut where
  | time (lo hi : ℚ)
  | jump (face : Bool) (rank : ℕ)

/-- The steps which the cut number `n` occupies (`[l,l)` for a time). -/
def Cut.steps (x : PalmSample) (a : S12.Address) (P : ℝ) (κ : ℚ) (u : Seeds) (n : ℕ) :
    Cut → Option (ℕ × ℕ)
  | .time lo hi =>
      let l := ⌊F05.peelingTime P * mosaicTime (u, []) (.mark lo hi n)⌋₊
      some (l, l)
  | .jump f r => ((jumpIndices x a P κ f)[r]?).map fun i => (i, i + 1)

/-- The cuts stand in their order, the gaps are nonempty and short and hide no large jump,
and the route goes on after the last cut. -/
def CutsGood (x : PalmSample) (a : S12.Address) (P : ℝ) (κ : ℚ) (s : ℝ) (u : Seeds)
    (cuts : List Cut) : Prop :=
  ∃ b e : ℕ → ℕ, e 0 = 0 ∧ e cuts.length < (requestTrace x a).length ∧
    ∀ n c, cuts[n]? = some c → c.steps x a P κ u n = some (b (n + 1), e (n + 1)) ∧
      e n < b (n + 1) ∧ ((b (n + 1) : ℝ) - e n ≤ s * F05.peelingTime P) ∧
      ∀ i ev, e n ≤ i → i < b (n + 1) → (requestTrace x a)[i]? = some ev →
        (stepSize ev.step : ℝ) ≤ κ * P

/-- Result of the convergence of ONE node: up to a time after `t` a fixed list of cuts is good
from some size on. The rings are bounded by `B`; the cutoff `q` in the unit `palmBlue` (used in
chronological names) selects the same jumps as `κ` in the unit `P`; the child of the designated
jump number `n` has the fixed primary number `kid n`. -/
def CutsStabilize {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) (ω : Ω)
    (a : S12.Address) (t s : ℝ) : Prop :=
  ∃ (κ q : ℚ) (cuts : List Cut) (kid : ℕ → ℕ) (B : ℝ),
    0 < κ ∧ (κ : ℝ) ≤ s ∧ 0 < q ∧ 0 < B ∧
    (∃ lo hi : ℚ, cuts.getLast? = some (.time lo hi) ∧ t < lo) ∧
    (∀ c ∈ cuts, ∀ lo hi, c = .time lo hi → 0 ≤ lo ∧ lo < hi) ∧
    (∀ u, InteriorSeeds u → ∀ᶠ j in atTop,
      CutsGood (p.finite j ω) a (p.scale j) κ s u cuts) ∧
    ∀ᶠ j in atTop,
      (∀ e ∈ requestTrace (p.finite j ω) a,
        ((q : ℝ) * palmBlue (p.finite j ω) < stepSize e.step ↔
          (κ : ℝ) * p.scale j < stepSize e.step) ∧
        ∀ side runs, e.step = .face side runs → (runs.length : ℝ) ≤ B * p.scale j) ∧
      ∀ n f r, cuts[n]? = some (.jump f r) → ∃ i e c,
        (jumpIndices (p.finite j ω) a (p.scale j) κ f)[r]? = some i ∧
        (requestTrace (p.finite j ω) a)[i]? = some e ∧
        finiteCaller (p.finite j ω) a = some c ∧
        finiteCaller (p.finite j ω) (child a (kid n)) = some (detachedCaller (p.finite j ω).2.1 c e)

/-- The block `b` treats every step before `T` of the caller `n` exactly once, and stops at `T`.
The steps `pos s`, `s ∈ K`, are designated; `s` is the name of the detached disk. `once`: a bridge owns
darts, and `Separate` does not see that one bridge is asked for twice. -/
structure StepChart (x : PalmSample) (P : ℝ) (u : Seeds) (n : S12.Address) (b : Block)
    (K : Finset ℕ) (pos : ℕ → ℕ) (T : ℕ) : Prop where
  named : b.Named n
  valid : ∀ i r, b.q[i]? = some r → (b.piece x P u i r).Valid P b.q (u, b.l)
  separate : ∀ i r j s, b.q[i]? = some r → b.q[j]? = some s → i ≠ j →
    (b.piece x P u i r).Separate (b.piece x P u j s)
  once : ∀ (i j : ℕ) (ε ε' : ℚ), b.q[i]? = some (.bridge n ε) → b.q[j]? = some (.bridge n ε') →
    (b.piece x P u i (.bridge n ε)).first = (b.piece x P u j (.bridge n ε')).first → i = j
  alive : T < (mosaicTrace x n).length
  stop : ∃ i t, b.q[i]? = some (.terminal n t) ∧ (b.piece x P u i (.terminal n t)).first = T
  inj : InjOn pos K
  kid : ∀ s ∈ K, pos s < T ∧ ∃ c e, mosaicCaller x n = some c ∧
    (mosaicTrace x n)[pos s]? = some e ∧ 0 < e.child.filling.1 ∧
    mosaicCaller x (child n s) = some (detachedCaller x.2.1 c e) ∧
    ∃ i r, b.q[i]? = some r ∧ r.isJump = true ∧ (b.piece x P u i r).first = pos s
  full : ∀ l < T, ∀ e, (mosaicTrace x n)[l]? = some e →
    (∃ i t v, b.q[i]? = some (.sweep n t v) ∧ (b.piece x P u i (.sweep n t v)).first ≤ l ∧
      l < (b.piece x P u i (.sweep n t v)).last) ∨
    (l ∈ pos '' K ∧ ∀ side runs, e.step = .face side runs → ∀ o < runs.length,
      ∃ i r, b.q[i]? = some r ∧ r.isJump = true ∧ (b.piece x P u i r).first = l ∧
        (b.piece x P u i r).outerStart ≤ o ∧ o < (b.piece x P u i r).outerStop)

/-- All pieces of a block are small in the placement. -/
def BlockSmall {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) (ω : Ω) (δ : ℝ) (j : ℕ)
    (u : Seeds) (b : Block) : Prop :=
  ∀ i r, b.q[i]? = some r →
    Small δ (p.placement ω j '' (b.piece (p.finite j ω) (p.scale j) u i r).cell)

end CriticalFK.P872
