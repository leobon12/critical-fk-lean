import CriticalFK.S20DefsSparse

noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal Topology Classical
namespace CriticalFK.S20

/-- L11.1 (necessary tests), pp.197–198. One deterministic slow stride and
epsilon_n decreasing to zero give all three finite witness alternatives at all
but epsilon_n N/L probes, simultaneously for every base. Includes the extra
same-filling separation and o(P) origin displacement. from: P10_13, L10_12,
U10_3_aperture, U10_3_interference, U10_3_helperTangent, E10_1, E11_1, E11_2.
The tolerance is exp(sqrt L); bases may coincide; phase is independent. -/
def L11_1_tests {Ω : Type} [MeasurableSpace Ω] (S : SparseSystem Ω) : Prop :=
  ∃ (m : ℕ → ℕ) (ε : ℕ → ℝ) (c C : ℝ) (omission : ℕ),
    SlowStride S.tangents.scales S.tangents.mainExperiment.parameters m ∧
    (∀ n, 0 < ε n) ∧ Antitone ε ∧ Tendsto ε atTop (𝓝 0) ∧ 0 < c ∧ 0 < C ∧
    (∀ n, MeasurableSet (FiniteWitnessEvent S n (m n) omission (ε n) c C)) ∧
    Tendsto (fun n => sparseLaw S n (m n)
      (FiniteWitnessEvent S n (m n) omission (ε n) c C)ᶜ) atTop (𝓝 0)

/-- L11.1 (remaining tags), p.198. After positions are fixed only finitely
many types, coordinates, directions and prescription indices remain, with
log count O_d(1+N/L). from: E11_2 and the finite witness tag alphabet.
Near-link q positions and filling positions are explicitly excluded from this count. -/
def L11_1_tags : Prop :=
  ∀ (c : ScaleParameters) (s : ℕ → LargeParameters) (m : ℕ → ℕ),
    AdmissibleSequence c s → SlowStride c s m →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ phase < m n,
      (residualTagCount c.moment (probes c (s n) (m n) phase).card : ℝ) ≤
        Real.exp (C * (1 + (s n).N / (Real.log c.shellRatio * m n)))

/-- L11.1, pp.197–198. Complete finite necessary-witness interface for
address counting, including repeated bases, origin bounds and separated requests.
from: P10_13, L10_12, U10_3_aperture, U10_3_interference,
U10_3_helperTangent, E10_1, E11_1, E11_2. -/
def L11_1 {Ω : Type} [MeasurableSpace Ω] (S : SparseSystem Ω) : Prop :=
  L11_1_tests S ∧ L11_1_tags

end CriticalFK.S20
