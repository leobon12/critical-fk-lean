import CriticalFK.S22StatementsCalibration
import CriticalFK.S18DefsScale

noncomputable section
open MeasureTheory Filter
open scoped Topology ENNReal NNReal Classical
namespace CriticalFK.S22

/-- Common extraction step, p.211. One subsequence and ONE deterministic
positive factor for area, the entire compact graph, the multiplicity-sensitive
nested loop collection, and mesh. from: T1.1, E1.2, P5.18, C5.19, P7.19,
P8.5, P9.9, P10.10, P11.13, U11.7a. The parameter q is the actual S18
quantile readout; this predicate is not asserted for arbitrary fabricated q. -/
def CommonJointExtraction {E Ω : Type} [MeasurableSpace Ω]
    {O : IGBlueprint.Window} {W : ℕ → Type} (q : S18.QuantileInput E Ω O W) : Prop :=
  ∀ (ξ : Set.Ioi (0 : ℝ)) (D : ST2.DGMetric), ST2.IsCriticalDG ξ D →
  ∀ n : ℕ → ℕ, Tendsto n atTop atTop →
    ∃ (s : ℕ → ℕ) (c : ℝ≥0), StrictMono s ∧ 0 < c ∧
      S03.WeakLimit (fun k => finiteJointMeasure ⟨n (s k)+1, Nat.succ_pos _⟩
        ((S18.scale q.a (S03.B (n (s k)+1)))⁻¹.toNNReal))
        (targetJointMeasure D c)

/-- P11.14, p.211. Joint subsequential comparison with b_n=B(B_n), not an
unrelated normalizing sequence. Includes the positive small-size extension.
from: CommonJointExtraction; S18.A_pos. The common target uses Pcrit and an
independent CLE; no marginal-coupling or random-factor substitute is allowed. -/
def P11_14 {E Ω : Type} [MeasurableSpace Ω]
    {O : IGBlueprint.Window} {W : ℕ → Type} (q : S18.QuantileInput E Ω O W) : Prop :=
  (∀ n : ℕ, 0 < S18.scale q.a (S03.B (n+1))) ∧ CommonJointExtraction q

/-- Carrier compatibility obligation for the two existing ST1/ST3 APIs.
from: ST1 loop parametrizations, ST3 loop quotient. It preserves occurrences,
including exact duplicates; nonconstant finite interfaces never hit the guard. -/
def FiniteCarrierCompatibility : Prop :=
  (∀ l : ST1.NonconstantLoop, ∃ k : ST3.NonconstantLoop, convertLoop l = some k) ∧
  (∀ (l m : ST1.NonconstantLoop) (k h : ST3.NonconstantLoop),
    convertLoop l = some k → convertLoop m = some h →
    ST3.dLoop k.val h.val = ST1.loopDistance l.val m.val ∧
    k.val.diameter = ST1.loopDiameter l.val) ∧
  (∀ (n : ℕ+) (s : ST1.Sample n),
    (ST4.finiteLoops (ST1.representative s.1).1 (ST1.representative s.1).2 s.2).card =
      ST1.interfaceCount (ST1.representative s.1).1.val (ST1.representative s.1).2)

end CriticalFK.S22
