import CriticalFK.S20DefsRecords
import CriticalFK.S20DefsEntropy
import CriticalFK.S03DefsDisks
import CriticalFK.S08DefsPeeling
import CriticalFK.S13DefsReference

/-! Elementary references and ordinary synthetic experiments, pp.187–191.
The record law keeps the full raw filling kernel, separately at every move.
No artificial normalization of a regular subset is performed. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Classical
namespace CriticalFK.S20

abbrev DiskPayload := S08.Filling
instance {Raw : Type*} : MeasurableSpace (RetainedMove Raw) := ⊤
instance {Raw : Type*} : MeasurableSingletonClass (RetainedMove Raw) := ⟨fun _ => trivial⟩
instance {Raw : Type*} : MeasurableSpace (RawBlock Raw) := ⊤
instance {Raw : Type*} : MeasurableSingletonClass (RawBlock Raw) := ⟨fun _ => trivial⟩
instance : MeasurableSpace SeamChunk := ⊤
instance : MeasurableSingletonClass SeamChunk := ⟨fun _ => trivial⟩
instance : MeasurableSpace RecordTags := ⊤
instance : MeasurableSingletonClass RecordTags := ⟨fun _ => trivial⟩
instance : MeasurableSpace (Option (SeamChunk × SeamChunk)) := ⊤
instance {Raw : Type*} : MeasurableSpace (MaskedRecord Raw) := ⊤
instance {Raw : Type*} : MeasurableSingletonClass (MaskedRecord Raw) := ⟨fun _ => trivial⟩

/-- The actual marked (5.1) mass, with the ring's geometric factor before the
inner-disk tilt. This is a pullback of the S03 coefficients, not a new raw law. -/
def markedMass (a : F14.Step) : ℝ≥0∞ := ENNReal.ofReal (S08.markedWeight a)

/-- Unnormalized joint mass of a marked move and its COMPLETE filling. -/
def markedContentLaw : Measure (F14.Step × DiskPayload) :=
  Measure.sum fun a : F14.Step => markedMass a •
    (S03.criticalDisk a.child).map (fun D => (a, (⟨a.child, D⟩ : DiskPayload)))

/-- Exact local tables are supplied by the occurrence reader. They are
deterministic functions of the same move/content, never independent marks. -/
def retainedMoveLaw (decorate : F14.Step × DiskPayload → RetainedMove DiskPayload) :
    Measure (RetainedMove DiskPayload) := markedContentLaw.map decorate

def blockLaw {Raw : Type*} (step : Measure (RetainedMove Raw)) (first : ℤ) (n : ℕ) :
    Measure (RawBlock Raw) :=
  (Measure.pi (fun _ : Fin n => step)).map (fun w => ⟨first, List.ofFn w⟩)

/-- Every lattice offset has its own prescribed box and mass. Bounds of order
P⁻¹ and normalization are assertions about these factors, not structure fields. -/
structure ReferenceFactors (Raw : Type*) where
  block : Fin 3 → Measure (RawBlock Raw)
  offset : Fin 6 → Measure ℤ
  seam : Measure (Option (SeamChunk × SeamChunk))
  directIntervals : List (List ℕ)
  tags : Measure RecordTags
  hasHelper : Bool
  dummyMass : ℝ≥0∞

def assembleRecord {Raw : Type*} (f : ReferenceFactors Raw)
    (w : Fin 3 → RawBlock Raw) (x : Fin 6 → ℤ)
    (seam : Option (SeamChunk × SeamChunk)) (tags : RecordTags) : BufferedRecord Raw :=
  ⟨w 0, w 1, fun i j => x ⟨2 * i.val + j.val, by omega⟩,
    seam, f.directIntervals, if f.hasHelper then some (w 2) else none,
    fun i => x ⟨4 + i.val, by omega⟩, tags⟩

/-- Independent blocks, offsets, seam chunks and finite tags; a helper's own
raw filling is already inside its block law. Different candidate helpers are
NOT multiplied together here. -/
def elementaryReference {Raw : Type*} (f : ReferenceFactors Raw) :
    Measure (MaskedRecord Raw) :=
  f.dummyMass • Measure.dirac none + (1 - f.dummyMass) •
    (((Measure.pi f.block).prod (Measure.pi f.offset)).prod
      (f.seam.prod f.tags)).map
      (fun z => some (assembleRecord f z.1.1 z.1.2 z.2.1 z.2.2))

def OffsetBoxes (f : ReferenceFactors DiskPayload) (P c C : ℝ)
    (boxes : Fin 6 → Finset ℤ) : Prop :=
  0 < c ∧ c ≤ C ∧ 0 < P ∧ ∀ i,
    IsProbabilityMeasure (f.offset i) ∧
    f.offset i ((boxes i : Set ℤ)ᶜ) = 0 ∧
    ∀ z ∈ boxes i, ENNReal.ofReal (c / P) ≤ f.offset i {z} ∧
      f.offset i {z} ≤ ENNReal.ofReal (C / P)

/-- Sampling ordinary disk pairs with macroscopic sizes mixed BEFORE the disk
draws. The two ordinary source/target marks are independent uniforms in [0,1].
No balanced stopping law is substituted for the ordinary targeted branches. -/
def syntheticSource (sizes : Measure (ℕ × ℕ)) :
    Measure ((ℕ × ℕ) × (DiskPayload × DiskPayload) × (Fin 4 → ℝ)) :=
  sizes.bind fun p =>
    (((S03.criticalDisk p.1).prod (S03.criticalDisk p.2)).map
      (fun D => (⟨p.1, D.1⟩, ⟨p.2, D.2⟩) : S03.Disk p.1 × S03.Disk p.2 →
        DiskPayload × DiskPayload)).bind fun D =>
      (Measure.pi (fun _ : Fin 4 => volume.restrict (Ico (0 : ℝ) 1))).map
        (fun u => (p, D, u))

/-- The observed synthetic record and buffers are actual readers of the
ordinary paired experiment. A kernel can include the ordinary targeted paths. -/
def syntheticRecordLaw {M : Type*} [MeasurableSpace M] [Countable M]
    (sizes : Measure (ℕ × ℕ))
    (K : Kernel ((ℕ × ℕ) × (DiskPayload × DiskPayload) × (Fin 4 → ℝ)) M)
    (read : M → BufferedRecord DiskPayload) (buff : Set M) :
    Measure (BufferedRecord DiskPayload) :=
  ((Measure.bind (syntheticSource sizes) K).restrict buff).map read

def Minorizes {X : Type*} [MeasurableSpace X]
    (ordinary reference : Measure X) (reg : Set X) (c : ℝ≥0∞) : Prop :=
  c • reference.restrict reg ≤ ordinary

example : markedMass (.face .left []) = 0 := by simp [markedMass, S08.markedWeight]
example : markedMass (.bridge .left 0) = markedMass (.bridge .right 0) := rfl
example {Raw : Type*} (f : ReferenceFactors Raw) (w : Fin 3 → RawBlock Raw)
    (x : Fin 6 → ℤ) (s : Option (SeamChunk × SeamChunk)) (t : RecordTags) :
    (assembleRecord f w x s t).helperOffsets 0 = x 4 := rfl
example {X : Type*} [MeasurableSpace X] (μ : Measure X) (s : Set X) :
    Minorizes μ μ s 1 := by
  simpa [Minorizes] using Measure.restrict_le_self (μ := μ) (s := s)

end CriticalFK.S20
