import CriticalFK.S14DefsCharts
import CriticalFK.S12DefsMosaics
import CriticalFK.S12DefsObservations
import CriticalFK.S11DefsPortions
import CriticalFK.S11DefsPools
import IGBlueprint.Chordal

/-! Data interfaces for the matching construction. These are raw data, with
no finiteness, probability, measurability, existence or success fields.
The full decorated-input law and its extraction are supplied by their owners;
statements are indexed by that experiment, not asserted for arbitrary raw data.
S/I/G and the interface and lattice codes are the S12/S13 types. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.S14

/-- The paper's ten intermediate buffers; this is matching-chart geometry. -/
structure MatchingBuffers where
  inner : Set Sph
  outer : Set Sph
  middle : Fin 10 → Set Sph
  ends : Fin 2 → Sph

def MatchingBuffers.Strict (b : MatchingBuffers) : Prop :=
  IsCompact b.inner ∧ IsOpen b.outer ∧
  (∀ i, IsOpen (b.middle i) ∧ IsCompact (closure (b.middle i))) ∧
  b.inner ⊆ b.middle 0 ∧ closure (b.middle 9) ⊆ b.outer ∧
  (∀ i j : Fin 10, i < j → closure (b.middle i) ⊆ b.middle j) ∧
  ∀ e, b.ends e ∉ closure b.outer

/-- Explicit target demands, in actual source-cut boundary coordinates.
The caller/birth keys and target interval itself come from S11. -/
abbrev TargetRequirement (E : Type) :=
  S11.HierarchyAddress × S11.TargetInterval E × Bool

/-- Matched local caller role, actual LOCAL target interval if any, and the
finite ordered anchor-piece prefix demanded of an exterior target. -/
abbrev TargetDemandCode (E : Type) := ℕ × Option (S11.TargetInterval E) × List ℕ

/-- All coordinates of the exact retained chart signature. -/
abbrev RetainedSignature (Interface S I G Lattice Case : Type) :=
  MatchingSignature (List S12.MosaicInstruction × List (Option ℕ) × List ℤ)
    ((List (Set Sph) × List S11.DirectedPortion) × List (List ℕ))
      Interface S I G Lattice Case

/-- A complete proposal, prior to correctness assertions. The full remote
schedule is in `mosaic`; `pieces`, `stars` and `terminals` are RETAINED LOCAL
sets including jump fillings;
neither a trunk trace nor a representative vertex stands in for them. -/
structure ChartProposal (E Signature : Type) where
  targets : List (TargetRequirement E)
  mosaic : S12.Mosaic
  retained : List Signature
  pieces : List (Set Sph)
  terminals : List (Set Sph)
  stars : List (Set Sph)
  distinguishedSlots : Finset ℕ
  /-- Actual source-origin coordinates at every retained interface. -/
  origins : List ℝ
  /-- Actual binding values; these may be endpoints of singleton viable intervals. -/
  thresholds : List ℝ
  /-- (left endpoint, right endpoint, cut), in matched LOCAL elapsed coordinates. -/
  clockCuts : List (ℝ × ℝ × ℝ)
  /-- Groupings use bounded local component indices, not remote operation numbers. -/
  localGrouping : List (List ℕ)

/-- Raw experiment for comparing countably many conditional exterior copies.
`L` contains actual local real heights, auxiliary phase data and PRIVATE pools.
The reference marked law retains FULL input, mosaic, parameters and marks.
Success/necessity predicates below are sets of geometric records, not theorem
fields; their measurability and nonemptiness are separate obligations. -/
structure MatchingProblem (X L Mark E Signature : Type)
    [MeasurableSpace X] [MeasurableSpace L] [MeasurableSpace Mark]
    [MeasurableSpace E] [MeasurableSpace Signature] where
  inputLaw : Measure X
  localData : X → L
  exterior : Kernel L X
  library : Kernel L Mark
  comparison : Measure (L × (ℕ → X) × Mark)
  buffers : MatchingBuffers
  rank : X → E → ℝ
  targetLength : X → S11.HierarchyAddress → Measure E
  localDemand : X → TargetRequirement E → Prop
  localRole : X → S11.HierarchyAddress → ℕ
  requiredPrefix : X → TargetRequirement E → List ℕ
  requirementCode : X → TargetRequirement E → Option (TargetDemandCode E)
  /-- Ordinary full branches are supplied by S11, with occurrence targets. -/
  branch : X → S11.HierarchyAddress → E → S11.DirectedPortion
  demandedBirths : X → Set S11.HierarchyAddress
  bornBy : X → List (TargetRequirement E) → Set S11.HierarchyAddress
  residualNegative : X → List (TargetRequirement E) → Set (Set Sph)
  /-- The actual finite proposal library, enumerated before any cost is read. -/
  proposal : X → Mark → ℕ → ChartProposal E Signature
  neutralMarked : Measure (X × Mark × ℕ)
  /-- Primitive validity of a finite mosaic in the owner's exploration. -/
  compatible : X → S12.Mosaic → Prop
  /-- Raw pieces needed by the protected tests, with all incidences included. -/
  needed : X → Set Sph
  /-- Actual retained signatures, computed from the input and selected mosaic. -/
  actualSignatures : X → S12.Mosaic → List Signature
  actualClockCuts : X → S12.Mosaic → List (ℝ × ℝ × ℝ)
  actualGrouping : X → S12.Mosaic → List (List ℕ)
  /-- Every relevant closed viable case, including singleton viability and
  point attachments; the exact-data statement proves none was discarded. -/
  requiredSignatures : X → S12.Mosaic → Set Signature

namespace MatchingProblem
variable {X L Mark E Signature : Type}
  [MeasurableSpace X] [MeasurableSpace L] [MeasurableSpace Mark]
  [MeasurableSpace E] [MeasurableSpace Signature]

abbrev Sample (D : MatchingProblem X L Mark E Signature) := L × (ℕ → X) × Mark

def chosen (D : MatchingProblem X L Mark E Signature)
    (select : D.Sample → ℕ → ℕ) (ω : D.Sample) (n : ℕ) : ChartProposal E Signature :=
  D.proposal (ω.2.1 n) ω.2.2 (select ω n)

/-- Positive OPEN demands, uniformly imposed before selecting copy-specific cuts. -/
def Births (D : MatchingProblem X L Mark E Signature)
    (select : D.Sample → ℕ → ℕ) : Prop :=
  ∀ᵐ ω ∂D.comparison, ∀ n,
    let p := D.chosen select ω n
    D.demandedBirths (ω.2.1 n) ⊆ D.bornBy (ω.2.1 n) p.targets ∧
    (∀ r ∈ p.targets,
      0 < D.targetLength (ω.2.1 n) r.1 (r.2.1.carrier (D.rank (ω.2.1 n)))) ∧
    (∀ C ∈ D.residualNegative (ω.2.1 n) p.targets,
      ¬ ((C ∩ D.buffers.middle 0).Nonempty ∧
         (C \ D.buffers.middle 4).Nonempty)) ∧
    ∀ C ∈ p.terminals, (C ∩ D.buffers.inner).Nonempty →
      closure C ⊆ D.buffers.middle 5

/-- Retention is whole-piece/all-star containment with strictly buffered support. -/
def Retention (D : MatchingProblem X L Mark E Signature)
    (select : D.Sample → ℕ → ℕ) : Prop :=
  ∀ᵐ ω ∂D.comparison, ∃ bound : ℕ, ∀ n,
    let p := D.chosen select ω n
    D.compatible (ω.2.1 n) p.mosaic ∧ p.mosaic.Interior ∧
    p.mosaic.Ordered ∧ p.mosaic.NoTerminalReuse ∧
    D.needed (ω.2.1 n) ⊆ ⋃ C ∈ p.pieces, C ∧
    (∀ C ∈ p.pieces ++ p.terminals ++ p.stars,
      (C ∩ D.buffers.inner).Nonempty → closure C ⊆ D.buffers.middle 5) ∧
    p.distinguishedSlots.card ≤ bound ∧
    p.pieces.length + p.terminals.length + p.stars.length + p.clockCuts.length ≤ bound ∧
    p.localGrouping = D.actualGrouping (ω.2.1 n) p.mosaic ∧
    p.localGrouping.length ≤ bound ∧
    ∀ group ∈ p.localGrouping, group.length ≤ bound ∧ ∀ i ∈ group, i < bound

/-- Diffuse shared cuts have finitely many matched local-coordinate patterns;
their actual path-clock readings, strict room and full-law support are explicit. -/
def ClockMatched (D : MatchingProblem X L Mark E Signature)
    (select : D.Sample → ℕ → ℕ) : Prop :=
  ∀ᵐ ω ∂D.comparison,
    (range (fun n => (D.chosen select ω n).clockCuts)).Finite ∧
    ∀ n, let p := D.chosen select ω n
      p.clockCuts = D.actualClockCuts (ω.2.1 n) p.mosaic ∧
      ∀ cut ∈ p.clockCuts,
        cut.1 < cut.2.1 ∧ cut.1 < cut.2.2 ∧ cut.2.2 < cut.2.1

/-- This is full marked-law domination, not merely positive geometric success. -/
def Supported (D : MatchingProblem X L Mark E Signature)
    (select : D.Sample → ℕ → ℕ) : Prop :=
  Measurable select ∧ ∀ n,
    D.comparison.map (fun ω => (ω.2.1 n, ω.2.2, select ω n)) ≪ D.neutralMarked

def Exact (D : MatchingProblem X L Mark E Signature)
    (select : D.Sample → ℕ → ℕ) : Prop :=
  ∀ᵐ ω ∂D.comparison, ∀ n,
    (D.chosen select ω n).retained =
      D.actualSignatures (ω.2.1 n) (D.chosen select ω n).mosaic ∧
    ∀ s ∈ D.requiredSignatures (ω.2.1 n) (D.chosen select ω n).mosaic,
      s ∈ (D.chosen select ω n).retained

/-- Catalogue depends on L and the neutral library, never on a readout label.
Every copy is covered on ONE conull event. -/
def FiniteCatalogue (D : MatchingProblem X L Mark E Signature)
    (select : D.Sample → ℕ → ℕ) : Prop :=
  ∃ catalogue : MatchingCatalogue L Mark Signature, Measurable catalogue ∧
    ∀ᵐ ω ∂D.comparison,
      CatalogueCovers (catalogue (ω.1, ω.2.2))
        (fun n => (D.chosen select ω n).retained)

end MatchingProblem

def emptyProposal {E Signature : Type} : ChartProposal E Signature :=
  ⟨[], S12.emptyMosaic, [], [], [], [], ∅, [], [], [], []⟩

theorem emptyProposal_slots {E Signature : Type} :
    (emptyProposal : ChartProposal E Signature).distinguishedSlots.card = 0 := rfl

/-- Compiled raw-data witness; it assumes no matching theorem. -/
def emptyMatchingProblem : MatchingProblem Unit Unit Unit Unit ℕ where
  inputLaw := Measure.dirac ()
  localData := fun _ => ()
  exterior := Kernel.const _ (Measure.dirac ())
  library := Kernel.const _ (Measure.dirac ())
  comparison := Measure.dirac ((), (fun _ => ()), ())
  buffers := ⟨∅, ∅, fun _ => ∅, fun _ => pole⟩
  rank := fun _ _ => 0
  targetLength := fun _ _ => 0
  localDemand := fun _ _ => False
  localRole := fun _ _ => 0
  requiredPrefix := fun _ _ => []
  requirementCode := fun _ _ => none
  branch := fun _ _ _ => Curve.const pole
  demandedBirths := fun _ => ∅
  bornBy := fun _ _ => ∅
  residualNegative := fun _ _ => ∅
  proposal := fun _ _ _ => emptyProposal
  neutralMarked := Measure.dirac ((), (), 0)
  compatible := fun _ H => H = S12.emptyMosaic
  needed := fun _ => ∅
  actualSignatures := fun _ _ => []
  actualClockCuts := fun _ _ => []
  actualGrouping := fun _ _ => []
  requiredSignatures := fun _ _ => ∅

example : emptyMatchingProblem.inputLaw univ = 1 := by
  simp [emptyMatchingProblem]

end CriticalFK.S14
