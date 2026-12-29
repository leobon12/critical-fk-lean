import CriticalFK.P1072Plan
import CriticalFK.P1074Outline
import IGBlueprint.Lib.N37_4FinTipHar

/-! P1156: interfaces for the descent of the first moments. The route needs
neither the union theorem nor a chart: interior tests are treated by nested
conditional laws, tests across the random boundaries by cut-offs. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1156
open S10 P801 P1072
open P1074 (ScalarLawOn)
open IGBlueprint.Lib.N37_4Fin (lapT)

/-- The complete law of the field given the record of ONE cell, with all
crossing tests, and the constant mean inside the cell. -/
def CellKernel : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (U : Window), S43.BoundedDisk U → ∀ (c : ℝ)
    (h : Ω → Fld U) (T : Ω → Hierarchy), HasFullGibbsLaw P U c h T →
    ∀ s : Address, ∃ g : Ω → Fld U,
      FullRecordOn (cellRecord U h T s) P U {ω | (T ω).active s} h g
        (fun ω => nodeWindow (T ω) s) ∧
      ∀ᵐ ω ∂P, (T ω).active s → S43.BoundedDisk (nodeWindow (T ω) s) ∧
        ∀ θ : Test U, tsupport θ ⊆ points (nodeWindow (T ω) s) →
          g ω θ = nodeHeight (T ω) s * ∫ z, θ z

/-- On the event that a fixed stable window lies in the cell, the record of
the cell is determined by the field off that window, up to null sets. -/
def CellLocality : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (U : Window), S43.BoundedDisk U → ∀ (c : ℝ)
    (h : Ω → Fld U) (T : Ω → Hierarchy), HasFullGibbsLaw P U c h T →
    ∀ (s : Address) (D : Window), StableWindow D → closure (points D) ⊆ points U →
    ∀ F : Set Ω, MeasurableSet[cellRecord U h T s] F →
      (∀ ω ∈ F, (T ω).active s ∧ D ≤ nodeWindow (T ω) s) →
      ∃ F' : Set Ω, MeasurableSet[exteriorRecord U D h] F' ∧ F =ᵐ[P] F'

/-- A statement about every admissible pair and every pair of addresses. -/
def ForPairs (S : ∀ (Ω : Type) (flags : MeasurableSpace Ω) [MeasurableSpace Ω]
    (_P : Measure Ω) (U V _O : Window) (_h : Ω → Fld U) (_k : Ω → Fld V)
    (_T _R : Ω → Hierarchy) (_G : Set Ω) (_s _t : Address), Prop) : Prop :=
  ∀ (Ω : Type) (𝒢 𝒦 flags : MeasurableSpace Ω) [MeasurableSpace Ω]
    (P : Measure Ω) (U V O : Window), S43.BoundedDisk U → S43.BoundedDisk V →
    ∀ (c d : ℝ) (h : Ω → Fld U) (k : Ω → Fld V) (T R : Ω → Hierarchy)
      (G : Set Ω), AdmissiblePair 𝒢 𝒦 flags P U V O c d h k T R G →
    ∀ s t : Address, S Ω flags P U V O h k T R G s t

/-- The joined record knows the common integer shift on the cell event. -/
def ShiftRecorded : Prop := ForPairs fun Ω flags _ P U V O h k T R G s t =>
  ∃ N : Ω → ℤ, Measurable[jointCellRecord flags U V h k T R s t] N ∧
    ∀ᵐ ω ∂P, ω ∈ cellEvent O G T R s t →
      ∀ a : AlignedRealLift U V O (h ω) (k ω), N ω = a.shift

/-- Every test of `U` is, in mean square on the cell event, a finite recorded
choice of tests supported IN the intersection plus a recorded variable. -/
def Truncation : Prop := ForPairs fun Ω flags _ P U V O h k T R G s t =>
  ∀ (φ : Test U) (ε : ℝ), 0 < ε →
    ∃ (N : ℕ) (ψ : Fin N → Test U) (C : Fin N → Set Ω) (Y : Ω → ℝ),
      (∀ i, MeasurableSet[jointCellRecord flags U V h k T R s t] (C i) ∧
        ∀ ω ∈ C i, ω ∈ cellEvent O G T R s t ∧
          tsupport (ψ i) ⊆ points (nodeWindow (T ω) s ⊓ nodeWindow (R ω) t)) ∧
      Measurable[jointCellRecord flags U V h k T R s t] Y ∧ MemLp Y 2 P ∧
      ∫ ω in cellEvent O G T R s t,
        (h ω φ - ((∑ i, (C i).indicator (fun ω => h ω (ψ i)) ω) + Y ω)) ^ 2 ∂P ≤ ε

/-- The law of the field given `𝓛` INSIDE the window `W`, on the event `E`:
characters of interior tests, and a conditional mean which kills Laplacians. -/
structure InteriorLaw {Ω : Type} (𝓛 : MeasurableSpace Ω) [MeasurableSpace Ω]
    (P : Measure Ω) (U : Window) (E : Set Ω) (h : Ω → Fld U) (W : Ω → Window) : Prop where
  char : ∀ φ : Test U, ScalarLawOn 𝓛 P {ω | ω ∈ E ∧ tsupport φ ⊆ points (W ω)}
    (fun ω => h ω φ) (P[fun ω => h ω φ | 𝓛]) (fun ω => greenCov (points (W ω)) φ φ)
  harm : ∀ u : Test U, ∀ᵐ ω ∂P, ω ∈ E → tsupport u ⊆ points (W ω) →
    (P[fun ω => h ω (lapT U u) | 𝓛]) ω = 0

/-- Decreasing enlargements of the stage records with explicit interior laws
in windows which exhaust the intersection. -/
def StageLaws : Prop := ForPairs fun Ω flags mΩ P U V O h k T R G s t =>
  ∃ (𝓐 : ℕ → MeasurableSpace Ω) (W' : ℕ → Ω → Window),
    Antitone 𝓐 ∧ (∀ n, 𝓐 n ≤ mΩ) ∧
    (∀ n, stageRecord (jointCellRecord flags U V h k T R s t) U
      (cellEvent O G T R s t) h
      (fun ω => nodeWindow (T ω) s ⊓ nodeWindow (R ω) t) n ≤ 𝓐 n) ∧
    (∀ n, Measurable[jointCellRecord flags U V h k T R s t] (W' n)) ∧
    (∀ᵐ ω ∂P, ω ∈ cellEvent O G T R s t → Monotone (fun n => W' n ω) ∧
      ⋃ n, points (W' n ω) = points (nodeWindow (T ω) s ⊓ nodeWindow (R ω) t)) ∧
    ∀ n, @InteriorLaw Ω (𝓐 n) mΩ P U (cellEvent O G T R s t) h (W' n)

/-- For every record between the joined one and the sample space which has the
Gaussian law inside the intersection, the interior means are already recorded
by the joined record. -/
def InteriorRecorded : Prop := ForPairs fun Ω flags mΩ P U V O h k T R G s t =>
  ∀ 𝓛 : MeasurableSpace Ω, jointCellRecord flags U V h k T R s t ≤ 𝓛 → 𝓛 ≤ mΩ →
    @InteriorLaw Ω 𝓛 mΩ P U (cellEvent O G T R s t) h
      (fun ω => nodeWindow (T ω) s ⊓ nodeWindow (R ω) t) →
    ∀ φ : Test U, ∃ Y : Ω → ℝ, Measurable[jointCellRecord flags U V h k T R s t] Y ∧
      ∀ᵐ ω ∂P, ω ∈ cellEvent O G T R s t →
        tsupport φ ⊆ points (nodeWindow (T ω) s ⊓ nodeWindow (R ω) t) →
        (P[fun ω => h ω φ | 𝓛]) ω = Y ω

end CriticalFK.P1156
