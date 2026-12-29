import CriticalFK.I01StatementsActual10
import CriticalFK.I01DefsActual10Picture

/-! Lemma 10.16 in two parts, pp.191--196: the ordinary sample has a protected separator,
and a protected separator is a certificate in every completion of the record. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.I01

/-- L10.16, first part, pp.192--193 (the near and far sets are closed, connected and
disjoint; corridor between them; open-port paths in units of `B(P)`). A buffered regular
ordinary sample has a separator of cost `K B(P)` which leaves the near set inside, the far
set outside, and stays `m` stars away from both, with probability tending to one for every
fixed `m` and every diverging `K`. For an initial wall it is a path between two rim ports
closed by a cap through the root face.
from: S09.P5_16, S09.P5_17, S09.P5_18, S09.L5_14, S08.P5_9, S08.L5_10, S20.L10_11, S20.U10_5_stars,
JoinedDiskRealization, FiniteFanRealization, P9_9, L9_8, E9_13_actual, S15.AlignedShellConclusion, ST4.T1_1. -/
def OrdinarySeparator_actual : Prop :=
  ∀ (red : Bool) (d : ℕ) (e : PassageCase) (δ : TargetedDesign), e.Valid d → δ.Valid →
  ∀ (m : ℕ) (r K : ℕ → ℝ), Tendsto r atTop atTop → Tendsto K atTop atTop →
    Tendsto (fun n => let P := unitPerimeter (r n)
      targetedLaw e δ (r n) P {y | y ∈ targetedBuffered e (r n) P ∧
        RegularRecord e (r n) P (passageRecord e (r n) P (targetedView e (r n) y)) ∧
        ¬ ProtectedSeparator red e (r n) P y m (K n * S18.scale A P)}) atTop (𝓝 0)

/-- L10.16, second part, pp.193--196 (exact pairings on all retained stars, no omitted
visits, odd side counts with a pinched root boundary). Deterministic for all large units:
there are names of the incidences, depending on the record only, and a number of stars, such
that a protected separator of ONE buffered regular sample gives a certificate, read from the
record, which is present in EVERY completion of the record, with the same odd sides and
without omitted visits.
from: S20.L10_11, S20.U10_3_scales, S20.U10_5_stars, S21.U11_1_Consumption, S03.E3_3, DiskEncoding,
JoinedDiskRealization, TutteRealization, SegmentGeometryRealization. -/
def SeparatorTransfer_actual : Prop := ∃ (N : IncidenceNames) (m : ℕ),
  ∀ (c : S20.ScaleParameters) (buffers : S19.Buffers) (s : ℕ → S20.LargeParameters)
    (interval : ℕ → ℕ) (e : PassageCase) (a : Fin c.moment) (level : ℕ → ℤ),
    buffers.Admissible → S20.AdmissibleSequence c s → e.Valid c.moment →
    (∀ᶠ n in atTop, level n ∈ S20.logLevels c (s n)) →
    let E := passageModel N c buffers s interval e a level
    ∀ᶠ n in atTop, let r := levelTime c (s n) (level n)
      let P := levelPerimeter c (s n) (level n)
      ∀ y ∈ targetedBuffered e r P, let R := passageRecord e r P (targetedView e r y)
        RegularRecord e r P R → ∀ budget : ℝ, ProtectedSeparator buffers.red e r P y m budget →
        ∃ C : S20.SeparatorCertificate, S20.EncodedBy (N.apply R) C ∧ C.Odd ∧ C.cost ≤ budget ∧
          ∀ z ∈ E.completions n (N.apply R), S20.CertificateIn E C n z ∧
            E.sideTrace C n z false = C.beforeSides ∧ E.sideTrace C n z true = C.afterSides ∧
            E.omittedVisits C n z = ∅

end CriticalFK.I01
