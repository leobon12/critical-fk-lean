import CriticalFK.S13DefsFiniteReference
import CriticalFK.S12DefsProjections
import CriticalFK.S12DefsBridges
import CriticalFK.S20DefsReference

/-! D7.14 with the full conditional step decoration and an exact integer
fiber. The remaining parameter is finite instruction syntax, not a free fiber
or a free decoration law. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical BigOperators
namespace CriticalFK.I01

/-- The owner reference carrier uses dependent sums. Their coproduct sigma
algebra has measurable singletons whenever every fiber does. -/
instance sigmaMeasurableSingleton {α : Type} {β : α → Type}
    [∀ a, MeasurableSpace (β a)] [∀ a, MeasurableSingletonClass (β a)] :
    MeasurableSingletonClass (Sigma β) where
  measurableSet_singleton z := by
    apply MeasurableSpace.measurableSet_iInf.mpr
    intro a
    change MeasurableSet (Sigma.mk a ⁻¹' {z})
    exact ((Set.countable_singleton z).preimage
      (fun x y h => by cases h; rfl)).measurableSet

abbrev StepDecoration := F14.Step × S08.Filling

/-- The marked step retains its entire run vector and its detached/inner disk.
Dividing by the raw increment mass is done only after checking forgetStep.
The target polygon of a negative move is not its decoration. -/
def stepDecorationMass (a : S08.RawMove) (z : StepDecoration) : ℝ≥0∞ :=
  if S08.forgetStep z.1 = a then
    ENNReal.ofReal (S08.markedWeight z.1) /
      ENNReal.ofReal (S08.moveWeight S03.cStar S03.f S03.gTilde a) *
      S13.terminalAtomMass (some z.1.child) z.2
  else 0

abbrev ReferenceRaw (sweeps chunks : ℕ) :=
  S13.RawReferenceStage StepDecoration sweeps chunks

def rawDiscrepancy {s c : ℕ} (a : ReferenceRaw s c) : F07.IntVec c :=
  fun j => ((a.2.2 j).sum : ℤ) - (a.2.1 j : ℤ)

def rawEndpoint {s c : ℕ} (a : ReferenceRaw s c) (j : Fin s) : ℤ × ℤ :=
  S12.integerEndpoint (fun i => (a.1.2 j i).1)

/-- Explicit row constraints for the retained n_r and two signed changes d_r.
Nonretained rows have no constraint here; they remain Gaussian fiber variables. -/
def retainedRow {s c : ℕ} (a : ReferenceRaw s c) : S12.LocalRowKind → Option ℤ
  | .outerSize j => if h : j < c then some (a.2.1 ⟨j, h⟩ : ℤ) else none
  | .sweepLeft j => if h : j < s then some (rawEndpoint a ⟨j, h⟩).1 else none
  | .sweepRight j => if h : j < s then some (rawEndpoint a ⟨j, h⟩).2 else none
  | _ => none

/-- Integral image coset, with the actual discrepancy and constant. All remote
columns remain until the column-absorption theorem proves their irrelevance.
Keeping them cannot accidentally saturate the lattice or erase a residue. -/
def exactReferenceFiber {d c B : ℕ} {dim : Fin B → ℕ}
    (p : S12.LocalProjection d c B dim) (b : Fin B) {s : ℕ}
    (a : ReferenceRaw s c) : Set (F07.IntVec (dim b)) :=
  {o | o - (p.C (rawDiscrepancy a) b + p.c b) ∈ p.lattice b ∧
    ∀ i z, retainedRow a (p.rowKind b i) = some z → o i = z}

/-- The unique terminal-size row supplies a degree. Ambiguous/missing rows or
negative values are invalid; no truncated negative degree becomes a disk. -/
def terminalDegree {d c B : ℕ} {dim : Fin B → ℕ}
    (p : S12.LocalProjection d c B dim) (b : Fin B)
    (o : F07.IntVec (dim b)) (terminal : ℕ) : Option ℕ :=
  if h : ∃! i, p.rowKind b i = .terminalSize terminal then
    if 0 ≤ o h.exists.choose then some (o h.exists.choose).toNat else none
  else none

def referenceCemetery (s c : ℕ) : ReferenceRaw s c :=
  (⟨fun _ => 0, fun _ i => Fin.elim0 i⟩, ⟨fun _ => 0, fun _ => []⟩)

/-- One deterministic Gaussian choice (mean zero, variance one) for every
instruction block; changing density is a comparison theorem, not extra data. -/
def referenceRecipe {d c B : ℕ} {dim : Fin B → ℕ}
    (program : S12.ProjectionProgram d c B dim) (b : Fin B)
    (s terminals : ℕ) :=
  S13.finiteReferenceRecipe s c (dim b) terminals stepDecorationMass
    (exactReferenceFiber program.compile b)
    (fun o j => terminalDegree program.compile b o j.val)
    (referenceCemetery s c) 0 1

def referenceLaw {d c B : ℕ} {dim : Fin B → ℕ}
    (program : S12.ProjectionProgram d c B dim) (b : Fin B)
    (s terminals : ℕ) (P : ℝ) :=
  S13.referenceExperiment (referenceRecipe program b s terminals) P

/-- Local instruction keys. The compiler, not a random sample, supplies them.
Repeated keys are rejected by the well-formedness statement. -/
structure ReferenceLayout (globalChunks : ℕ) where
  sweeps : List ℕ
  chunks : List (Fin globalChunks)
  terminals : List ℕ
  /-- Chunks which begin at the marked link of the central ring. -/
  heads : List (Fin globalChunks) := []

def ReferenceLayout.Valid {c : ℕ} (l : ReferenceLayout c) : Prop :=
  l.sweeps.Nodup ∧ l.chunks.Nodup ∧ l.terminals.Nodup

def localDiscrepancy {c : ℕ} (l : ReferenceLayout c)
    (a : ReferenceRaw l.sweeps.length l.chunks.length) : F07.IntVec c :=
  fun j => ∑ i : Fin l.chunks.length,
    if l.chunks[i] = j then rawDiscrepancy a i else 0

def localRetainedRow {c : ℕ} (l : ReferenceLayout c)
    (a : ReferenceRaw l.sweeps.length l.chunks.length) :
    S12.LocalRowKind → Option ℤ
  | .outerSize j =>
      ((List.finRange l.chunks.length).find? (fun i => l.chunks[i].val = j)).map
        (fun i => (a.2.1 i : ℤ))
  | .sweepLeft j =>
      ((List.finRange l.sweeps.length).find? (fun i => l.sweeps[i] = j)).map
        (fun i => (rawEndpoint a i).1)
  | .sweepRight j =>
      ((List.finRange l.sweeps.length).find? (fun i => l.sweeps[i] = j)).map
        (fun i => (rawEndpoint a i).2)
  | _ => none

/-- Remote discrepancies are zero in this representative. U7.11b must prove
their columns lie in the same integral lattice before this recipe is used. -/
def localReferenceFiber {d c B : ℕ} {dim : Fin B → ℕ}
    (p : S12.LocalProjection d c B dim) (b : Fin B) (l : ReferenceLayout c)
    (a : ReferenceRaw l.sweeps.length l.chunks.length) : Set (F07.IntVec (dim b)) :=
  {o | o - (p.C (localDiscrepancy l a) b + p.c b) ∈ p.lattice b ∧
    ∀ i z, localRetainedRow l a (p.rowKind b i) = some z → o i = z}

/-- The marked link is uniform among all links of the central ring, so the run which contains it is
size-biased: its mass is (r+1) 2^(-r-2), which is (r+1)/2 times the geometric mass (K32). -/
def headBias {c : ℕ} (l : ReferenceLayout c)
    (a : ReferenceRaw l.sweeps.length l.chunks.length) : ℝ≥0∞ :=
  ∏ i, if l.chunks[i] ∈ l.heads then (((a.2.2 i).headD 0 : ℝ≥0∞) + 1) / 2 else 1

/-- The recipe of p. 123, with the true law of the first run of the central ring. -/
def localReferenceRecipe {d c B : ℕ} {dim : Fin B → ℕ}
    (program : S12.ProjectionProgram d c B dim) (b : Fin B)
    (l : ReferenceLayout c) :=
  { S13.finiteReferenceRecipe l.sweeps.length l.chunks.length (dim b) l.terminals.length
      stepDecorationMass (localReferenceFiber program.compile b l)
      (fun o j => terminalDegree program.compile b o l.terminals[j])
      (referenceCemetery l.sweeps.length l.chunks.length) 0 1 with
    firstMass := fun P a => S13.rawReferenceMass stepDecorationMass P a * headBias l a }

def localReferenceLaw {d c B : ℕ} {dim : Fin B → ℕ}
    (program : S12.ProjectionProgram d c B dim) (b : Fin B)
    (l : ReferenceLayout c) (P : ℝ) :=
  S13.referenceExperiment (localReferenceRecipe program b l) P

@[simp] theorem decoration_wrong_increment (a : S08.RawMove) (z : StepDecoration)
    (h : S08.forgetStep z.1 ≠ a) : stepDecorationMass a z = 0 := by
  simp [stepDecorationMass, h]

theorem reference_fiber_exact {d c B : ℕ} {dim : Fin B → ℕ}
    (p : S12.LocalProjection d c B dim) (b : Fin B) {s : ℕ}
    (a : ReferenceRaw s c) (o : F07.IntVec (dim b))
    (h : o ∈ exactReferenceFiber p b a) :
    o - (p.C (rawDiscrepancy a) b + p.c b) ∈ p.lattice b := h.1

end CriticalFK.I01
