import CriticalFK.S13StatementsProjection

noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace CriticalFK.S13

/-- U7.4-embedded, pp.125–126. A NEW conditional embedding extension preserves
the abstract reference kernel and both original marginals. It does not assert
that an arbitrary old coupling of embedding and payload is unchanged.
from: P5.16, P5.18, E7.2; standard Borel conditional extension. -/
def U7_4_embedded : Prop :=
  ∀ (T E U : Type) [MeasurableSpace T] [MeasurableSpace E] [MeasurableSpace U]
    (P : Measure (T × U)) [IsFiniteMeasure P]
    (K : Kernel T U) [IsMarkovKernel K] (q : Kernel T E) [IsMarkovKernel q],
    P = P.fst ⊗ₘ K →
    let J := F08.extend P q
    J = J.fst ⊗ₘ K.comap Prod.fst measurable_fst ∧
    J.fst = P.fst ⊗ₘ q ∧
    J.map (fun z => (z.1.1, z.2)) = P

/-- U7.4-embedded-compatible, pp.125–128. The actual all-incidence comparison
relation holds in the RESAMPLED extension, jointly with all retained readouts.
from: P5.16, P5.18, U7.4-envelope; compatible conditional placements.
Repair G7: this is a separate geometric obligation, not a consequence of
preserving the two marginals. `compatible` is the upstream closed relation. -/
def U7_4_embedded_compatible {T E U : Type}
    [MeasurableSpace T] [MeasurableSpace E] [MeasurableSpace U]
    (P : Measure (T × U)) (q : Kernel T E)
    (compatible : T → E → U → Prop) : Prop :=
  ∀ᵐ z ∂F08.extend P q, compatible z.1.1 z.1.2 z.2

/-- U7.4-neutral, p.126. A FIXED full profile vector whose law given input and
marks reads only the input has the same law after selecting or forgetting marks.
This general observation theorem covers arbitrary standard measurable carriers.
from: X-StdBorel; pushforward of a composition product.
It never infers independence from an arbitrary mixture of product laws. -/
def U7_4_neutral : Prop :=
  ∀ (X Ξ C V : Type) [MeasurableSpace X] [MeasurableSpace Ξ]
    [MeasurableSpace C] [MeasurableSpace V]
    (P : Measure ((X × Ξ) × V)) [IsFiniteMeasure P]
    (K : Kernel X V) [IsMarkovKernel K] (select : X × Ξ → C),
    Measurable select → P = P.fst ⊗ₘ K.comap Prod.fst measurable_fst →
    let J := P.map (fun z => ((z.1.1, select z.1), z.2))
    let Q := P.map (fun z => (z.1.1, z.2))
    J = J.fst ⊗ₘ K.comap Prod.fst measurable_fst ∧ Q = Q.fst ⊗ₘ K

/-- L7.18-marks, p.126. Neutral marks have their prescribed conditional law
jointly with primary readouts. Ordered jump selections include their bounded
counting multiplicity; the known law q includes that intensity and normalization.
from: L7.2, D7.5, P5.11, U7.4-embedded; finite marked-cylinder convergence. -/
def L7_18_marks {X Ξ V : Type} [MeasurableSpace X] [MeasurableSpace Ξ]
    [MeasurableSpace V] (P : Measure ((X × Ξ) × V))
    (primary : Measure (X × V)) (q : Kernel X Ξ) : Prop :=
  P = F08.extend primary q

/-- L7.18, p.126. The same chart-independent profile kernel is valid with all
neutral marks, with their selected successful chart, and with the input alone.
Success is input/mark measurable; for a partial selection use its success
restriction, and exhaust the countable library before claiming the full law.
from: L7.18-marks, E7.2, U7.4-embedded, U7.4-neutral, L7.4, U7.4-envelope. -/
def L7_18 {X Ξ C V : Type} [MeasurableSpace X] [MeasurableSpace Ξ]
    [MeasurableSpace C] [MeasurableSpace V]
    (P : Measure ((X × Ξ) × V)) (K : Kernel X V) (select : X × Ξ → C) : Prop :=
  P = P.fst ⊗ₘ K.comap Prod.fst measurable_fst ∧
  let J := P.map (fun z => ((z.1.1, select z.1), z.2))
  let Q := P.map (fun z => (z.1.1, z.2))
  J = J.fst ⊗ₘ K.comap Prod.fst measurable_fst ∧ Q = Q.fst ⊗ₘ K

end CriticalFK.S13
