import CriticalFK.S45Defs
import CriticalFK.S47Statements

/-!
# S45, definitions for parts U2, U3 (packets HU3, HU4)

-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Metric Filter Topology IGBlueprint
open scoped ENNReal

namespace CriticalFK.S45

/-! ## Strands of an annulus in a slit domain, seen from the half-plane

`F` is a conformal map of `H` onto the remaining domain; the tip is the image of `0`, the target the image of `∞`. -/

/-- The part of the annulus `s < |F - z| < R` which contains `F a`: a strand of the annulus in the domain. -/
def lane (F : ℂ → ℂ) (z : ℂ) (s R : ℝ) (a : ℂ) : Set ℂ :=
  connectedComponentIn (H ∩ {v | s < dist (F v) z ∧ dist (F v) z < R}) a

/-- `V` does not separate the tip from the target (`0` from `∞` in `H`). -/
def Unforced (V : Set ℂ) : Prop :=
  ∃ A : Set ℂ, IsConnected A ∧ A ⊆ H \ V ∧ (0 : ℂ) ∈ closure A ∧ ¬ Bornology.IsBounded A

/-- The curve visits both ends of some unforced strand. A curve which crosses such a strand does this. -/
def crossesUnforced (F : ℂ → ℂ) (z : ℂ) (s R : ℝ) : Set Curve :=
  {d | ∃ a ∈ d.finiteTrace ∩ H, ∃ b ∈ d.finiteTrace ∩ H, dist (F a) z ≤ 2 * s ∧ R / 2 ≤ dist (F b) z ∧
    b ∈ lane F z s R a ∧ Unforced (lane F z s R a)}

/-- The estimate (B) for one law, at all real points and scales (the last clause of `S47.BoundaryPast`). -/
def CapBound (C k : ℝ) (μ : Measure Curve) : Prop :=
  ∀ x : ℝ, x ≠ 0 → ∀ s ∈ Ioo (0 : ℝ) 1, μ (S47.meetsBall (x : ℂ) (s * |x|)) ≤ ENNReal.ofReal (C * s ^ k)

/-! ## The middle part of a chord, given a piece at each end -/

/-- `c` stopped by `S` from its start at time `t`, and `c` traversed backwards stopped by `T` at time `u`. -/
def Between (S T : PrefixStop) (c : Curve) (t u : ℝ) : Prop :=
  0 ≤ t ∧ t < u ∧ u ≤ 1 ∧ c.part 0 t = S.cut c ∧ c.part 1 u = T.cut c.rev

/-- Both rules stop and something is left between the two pieces. -/
def twoLive (S T : PrefixStop) : Set Curve := {c | c ∈ S.hits ∧ c.rev ∈ T.hits ∧ ∃ t u, Between S T c t u}

/-- What is left. -/
def middle (S T : PrefixStop) (c : Curve) : Curve :=
  Classical.epsilon fun d => ∃ t u, Between S T c t u ∧ d = c.part t u

end CriticalFK.S45
