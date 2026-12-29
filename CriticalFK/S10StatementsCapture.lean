import CriticalFK.S10DefsCapture
import CriticalFK.S10StatementsFans
import CriticalFK.S07DefsEndpoints
import CriticalFK.S09DefsComparison
import CriticalFK.S08DefsSlots

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.S10

/-- A disk with a source and an ordinary list of targets, all drawn before the fresh field.
The marks may depend on the disk: they are sampled from its boundary length. -/
abbrev MarkSample := S04.DiskState × ℂ × (ℕ → ℂ)

/-- Marks which are ordinary almost surely. Fixed marks are the Dirac case. -/
def OrdinaryMarks (P : Measure MarkSample) : Prop :=
  IsProbabilityMeasure P ∧
    ∀ᵐ m ∂P, OrdinaryTargets dWin (pt m.2.1) (fun n => pt (m.2.2 n))

/-- What holds almost surely for every mixture of the marked critical disks of given side
lengths holds for the disk with the source and each target of the list. This makes the
statements about the critical cut (P5.3), in particular its length clock, available for
each branch. Repair: before, R was asked for every FIXED pair of side
lengths. For sampled marks the pair has a diffuse law, and then some R, not measurable,
holds almost surely for every pair and fails for the mixture, so no sampled marks were
readable. For a measurable R the two forms agree. -/
def ReadableMarks (P : Measure MarkSample) : Prop :=
  ∀ j, ∀ R : S05.MarkedD → Prop,
    (∀ ρ : Measure (ℝ × ℝ), IsProbabilityMeasure ρ → (∀ᵐ z ∂ρ, z ∈ F04.positiveQuadrant) →
      ∀ᵐ d ∂ρ.bind (S05.J 2), R d) →
      ∀ᵐ m ∂P, R ((m.1, m.2.1), m.2.2 j)

/-- The loops of the full layer which a set of the sphere meets. -/
def metLoops (U : Window) (A : Layer) (T : Set Sph) : Set ℕ :=
  {n | CellIndex U A n ∧ (pt '' frontier (points (cell U A n)) ∩ T).Nonempty}

/-- The times strictly inside an excursion. -/
def inExcursion (g : S05.Geometry) : Set ℝ≥0 :=
  {t | ∃ n a b, g.excursion n = some (a, b) ∧ t ∈ Ioo a b}

/-- The signed exploration is a path from x to y; off its excursions it draws the level line
of height c; each excursion traces, once around and away from the past, one loop of the
signed CLE4 which the line meets; each loop met is traced. -/
def LoopTours (c : ℝ) (x y : ℂ) (J : Fld dWin) : Prop :=
  let g := (S07.signedExploration (c * heightGap) x y J).geometry
  let β := S05.parentTrace (S07.geometricMarks x y) g
  let p := branch dWin c (pt x) (pt y) J
  let A := fullLayer dWin c J
  Tendsto β atTop (𝓝 y) ∧
  p.trace = insert (pt y) (pt '' (β '' (inExcursion g)ᶜ)) ∧
  (∀ n a b, g.excursion n = some (a, b) →
    S05.IsLoopTour β a b ∧ Disjoint (β '' Ioo a b) (β '' Icc 0 a) ∧
    ∃ k ∈ metLoops dWin A p.trace, frontier (points (cell dWin A k)) = β '' Icc a b) ∧
  ∀ k ∈ metLoops dWin A p.trace, ∃ n a b, g.excursion n = some (a, b) ∧
    frontier (points (cell dWin A k)) = β '' Icc a b

/-- The set identity which follows from `LoopTours` (`P212.trunkIdentity_of_tours`): the
exploration from x to y consists of the level line of height c from x to y and of the loops
of the signed CLE4 which this line meets, up to the circle. -/
def TrunkIdentity (c : ℝ) (x y : ℂ) (J : Fld dWin) : Prop :=
  let g := (S07.signedExploration (c * heightGap) x y J).geometry
  let p := branch dWin c (pt x) (pt y) J
  let A := fullLayer dWin c J
  pt '' range (S05.parentTrace (S07.geometricMarks x y) g) ∪ frontier (onSphere dWin) =
    p.trace ∪ (⋃ n ∈ metLoops dWin A p.trace, pt '' frontier (points (cell dWin A n))) ∪
      frontier (onSphere dWin)

/-- P5.7, p. 63: "jointly with the signed non-nested CLE the central level line plus tracing
of its encountered loops is the symmetric bSLE exploration". First clause: the trace of the
exploration in the field, excursion by excursion, for marks with any law independent of the
field. Second clause:
the trunk of the full branch of Section 5 is the directed level line `branch` of Section 6.
It is stated here since
S07 does not know `branch`. True only for an exploration whose loop labels follow the side
of the loop.
from: S07.P5_7a, S07.P5_3, L6.5; X-MSW-CPI (CLE percolations, Proposition 5.3 (ii)). -/
def P5_7_line : Prop :=
  (∀ c : ℝ, ∀ ν : Measure (ℂ × ℂ), IsProbabilityMeasure ν →
    (∀ᵐ e ∂ν, e.1 ∈ S04.boundaryCircle ∧ e.2 ∈ S04.boundaryCircle ∧ e.1 ≠ e.2) →
      ∀ᵐ w ∂ν.prod (gffLaw dWin (fun _ => c * heightGap)), LoopTours c w.1.1 w.1.2 w.2) ∧
  ∀ P : Measure MarkSample, OrdinaryMarks P → ReadableMarks P → ∀ c : ℝ,
    ∀ᵐ w ∂P.prod (gffLaw dWin (fun _ => c * heightGap)), ∀ j,
      let b := fullFanBranch w.1.1 c w.1.2.1 (w.1.2.2 j) w.2
      branch dWin c (pt w.1.2.1) (pt (w.1.2.2 j)) w.2 = Curve.ofFun fun u =>
        pt (S07.completedTrunk b (u.toNNReal * b.exploration.lifetime.toNNReal))

/-- P6.7 birth clause, pp. 96–97. Every return is one actual untouched
negative offspring and conversely; the inherited open interval is empty.
Disk and marks have a joint law, independent of the field.
Before, the marks were fixed before the DISK; but the users (`S11.U6_birthAttachments`,
Section 7) sample them from the boundary length of the same disk, which is not absolutely
continuous, so the null sets of disks could not be integrated.
from: D6.6 (repaired), L6.5, P5.3, P5_7_line, E6.1. -/
def P6_7_capture : Prop := ∀ P : Measure MarkSample, OrdinaryMarks P → ReadableMarks P →
  ∀ c : ℝ, ∀ᵐ w ∂P.prod (gffLaw dWin (fun _ => c * heightGap)),
    FiniteCapture w.1.1 c w.1.2.1 w.1.2.2 w.2 ∧
    CapturedConversely w.1.1 c w.1.2.1 w.1.2.2 w.2

/-- P6.7 finite-test clause. Exact equality on every interior compact, with a
sample-dependent index, plus uniform vanishing of remaining negative pockets.
The length clock is not read, so the marks need only be ordinary (fixed marks included).
from: L6.5, D6.6 (repaired), E6.1, P5.3, P5_7_line. -/
def P6_7_stabilization : Prop := ∀ P : Measure MarkSample, OrdinaryMarks P →
  ∀ c : ℝ, ∀ᵐ w ∂P.prod (gffLaw dWin (fun _ => c * heightGap)),
    CompactStabilization w.1.1 c w.1.2.1 w.1.2.2 w.2 ∧
    UncapturedMesh w.1.1 c w.1.2.1 w.1.2.2 w.2

/-- P6.7 chart clause, pp. 96–97. Physical compact stabilization and mesh
hold in every bounded Jordan caller chart fixed before its fresh field. The
birth code is unchanged by this scalar-coordinate transport.
from: P6_7_capture, P6_7_stabilization; Jordan boundary continuity. -/
def P6_7_charts : Prop := ∀ P : Measure MarkSample, OrdinaryMarks P → ReadableMarks P →
  ∀ c : ℝ, ∀ (U : Window) (f : ℂ → ℂ), JordanConformalMap f U →
    ∀ᵐ w ∂P.prod (gffLaw dWin (fun _ => c * heightGap)),
      FiniteCapture w.1.1 c w.1.2.1 w.1.2.2 w.2 ∧
      CapturedConversely w.1.1 c w.1.2.1 w.1.2.2 w.2 ∧
      ChartCompactStabilization f U w.1.1 c w.1.2.1 w.1.2.2 w.2 ∧
      ChartUncapturedMesh f w.1.1 c w.1.2.1 w.1.2.2 w.2

/-- P6.7, pp. 96–97. Return containment, exact negative-birth identification,
finite capture, and stabilization. The lists have any law independent of the fresh
field; the law of the marks given the disk is free.
from: E6.1, P6_7_capture, P6_7_stabilization, P6_7_charts. -/
def P6_7 : Prop := E6_1 ∧ P6_7_capture ∧ P6_7_stabilization ∧ P6_7_charts

/-- U6.2d, p. 97, general deterministic all-occurrences bridge. The concrete
occurrences are S08 slots, so repeated physical vertices remain distinct.
Every surviving original slot has one image approaching BOTH the caller rim
and the matched return closure. Compact separation forces eventual absence.
This is exactly the general part used from the S09 comparison, not a claim
that weak convergence of lengths proves absence.
from: P6.7, E6.1, P5.11, L5.14, P5.16. -/
def U6_2d : Prop := ∀ (U : Window) (K : Set ℂ), IsCompact K → K ⊆ points U →
  ∀ (frames : ℕ → S08.SlotFrame) (survives : ℕ → ℕ → Prop)
    (image : ℕ → ℕ → ℂ),
    (∀ n i, survives n i → i ∈ (frames n).slots) →
    (∀ ε > 0, ∀ᶠ n in atTop, ∀ i, survives n i →
      (∃ z ∈ K, dist (image n i) z < ε) ∧
      (∃ z ∈ frontier (points U), dist (image n i) z < ε)) →
        ∀ᶠ n in atTop, ∀ i, ¬ survives n i

end CriticalFK.S10
