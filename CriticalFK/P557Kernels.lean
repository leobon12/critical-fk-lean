import CriticalFK.P557Good
import CriticalFK.I01StatementsActualConversion
import CriticalFK.I01DefsSharedInput

/-! P557: the shells of U8.5-advance as patches of the actual maps, and the four statements from which the repaired
advance is assembled (P557Assembly). All shells are read through ONE test at the fixed prototype ring around 10. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical BigOperators
namespace CriticalFK.P557
open CriticalFK.S15 CriticalFK.I01

/-- The ring 1/2 < |w| < 3, the window of all shells. -/
def ringWindow : Window :=
  ⟨{z : ℂ | 1/2 < ‖z‖ ∧ ‖z‖ < 3},
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)⟩

/-- Compact set of the prototype ring in which the test reads. -/
def protoBand : Set ℂ := {w | 5/8 ≤ dist w 10 ∧ dist w 10 ≤ 11/4}

abbrev ringAt (c : GridCode) : Shell := gridShell ringGeometry c

/-- The disk of radius 4r around the centre avoids the marks 0 and 1. -/
def Free (c : GridCode) : Prop := MarkFree (Metric.closedBall (ringAt c).center (4 * (ringAt c).radius))

/-- The rings of the codes in s are pairwise disjoint. -/
def Separated (s : Finset GridCode) : Prop :=
  ∀ c ∈ s, ∀ d ∈ s, c ≠ d → Disjoint (shellBand ringGeometry (ringAt c)) (shellBand ringGeometry (ringAt d))

/-- Both fields near the shell c, at its label. -/
def shellPair (c : GridCode) (F : PlaneField × S10.AuxiliaryField) : LocalPair ringWindow :=
  zoomPair ringWindow (ringAt c).center (ringAt c).radius (labelHeight 0 (ringAt c).label) F.1 F.2

/-- Both fields near the prototype ring: centre 10, radius 1, no additional height. -/
def protoPair (F : PlaneField × S10.AuxiliaryField) : LocalPair ringWindow := zoomPair ringWindow 10 1 0 F.1 F.2

section
variable {Ω : Type} [MeasurableSpace Ω]

/-! All shells are read in the chart `marks`: `U8_2_conversion_actual` and T7.24 hold only there. The
quantiles stand in the chart `sphere`; `FrameKernels` and `EvenRed` lead from one chart to the other. -/

abbrev chartFields (v : FieldInput) : PlaneField × S10.AuxiliaryField := inputFields .marks v
abbrev fieldLaw (x : RawSurfaceData Ω) : Measure (Ω × S10.WallSample) := surfaceLaw .marks x
/-- The law of the full input. (The law of the embedded input alone is `I01.inputLaw`.) -/
abbrev inputLaw (x : RawSurfaceData Ω) : Measure FieldInput := fieldInputLaw .marks x

/-- Profiles of the prototype ring, first cost label. -/
def protoReading (x : RawSurfaceData Ω) (T : CostUnits) (s : Ω × S10.WallSample) : LocalProfiles :=
  restrictProfiles protoBand (surfaceProfiles .marks x T s.1) 0

/-- Profiles of the ring c, carried to the prototype ring by w ↦ centre + r (w - 10). -/
def shellReading (x : RawSurfaceData Ω) (T : CostUnits) (c : GridCode) (s : Ω × S10.WallSample) : LocalProfiles :=
  movedProfiles ((ringAt c).center - (ringAt c).radius * 10) (ringAt c).radius protoBand
    (surfaceProfiles .marks x T s.1) 0

/-- Conditional laws given the FULL input. -/
def protoKernel (x : RawSurfaceData Ω) (T : CostUnits) [IsFiniteMeasure (fieldLaw x)] :
    Kernel FieldInput LocalProfiles := condDistrib (protoReading x T) (fieldInput x) (fieldLaw x)

instance (x : RawSurfaceData Ω) (T : CostUnits) [IsFiniteMeasure (fieldLaw x)] : IsMarkovKernel (protoKernel x T) := by
  unfold protoKernel; infer_instance

def shellKernel (x : RawSurfaceData Ω) (T : CostUnits) (c : GridCode) [IsFiniteMeasure (fieldLaw x)] :
    Kernel FieldInput LocalProfiles := condDistrib (shellReading x T c) (fieldInput x) (fieldLaw x)

instance (x : RawSurfaceData Ω) (T : CostUnits) (c : GridCode) [IsFiniteMeasure (fieldLaw x)] :
    IsMarkovKernel (shellKernel x T c) := by
  unfold shellKernel; infer_instance

/-- Prototype kernels of all members of a family at one input. -/
def protoVector (x : ℕ → RawSurfaceData Ω) (T : ℕ → CostUnits) [∀ e, IsFiniteMeasure (fieldLaw (x e))]
    (v : FieldInput) : ℕ → ProbabilityMeasure LocalProfiles :=
  fun e => ⟨protoKernel (x e) (T e) v, inferInstance⟩

/-- Private pools, one for each index, independent of each other and of both fields on the whole plane. -/
def IsPools (x : RawSurfaceData Ω) {ι : Type} [Fintype ι] (κ : Kernel FieldInput (ι → Seeds)) : Prop :=
  IsMarkovKernel κ ∧ ((inputLaw x) ⊗ₘ κ).map (fun v => (chartFields v.1,v.2)) =
    ((inputLaw x).map chartFields).prod (Measure.pi fun _ => seedsLaw)

end

/-- P8.1 (p. 139) for samples which are only conditionally independent in the sense of a product bound. The constants
come first. -/
def AlignedRings : Prop :=
  ∃ (q₀ β a : ℝ) (M : ℕ), 0 < q₀ ∧ 0 < β ∧ 0 < a ∧
    ∀ K : Set ℂ, MarkFree K → ∀ (E : Type) [MeasurableSpace E] (P : Measure E) [IsProbabilityMeasure P]
      (F : E → PlaneField × S10.AuxiliaryField) (bad : GridCode → Set E)
      (B : ℤ → LocalPair ringWindow → ℝ≥0∞), AEMeasurable F P →
      (∀ (W : Window) (R : ℝ), MarkFree (closure (points W)) → closure (points W) ⊆ Metric.ball 0 R →
        P.map (fun e => S16.localFields W (F e)) ≪ prototypePairLaw W R) →
      (∀ i, Measurable (B i) ∧ ∀ f, B i f ≤ 1) →
      (∀ i : ℕ, ∫⁻ f, B i f ∂prototypePairLaw ringWindow 4 ≤ ENNReal.ofReal q₀) →
      (∀ c, NullMeasurableSet (bad c) P) →
      (∀ s : Finset GridCode, Separated s → (∀ c ∈ s, Free c ∧ 0 ≤ (ringAt c).label) →
        ∀ A : Set (PlaneField × S10.AuxiliaryField), MeasurableSet A →
          P {e | F e ∈ A ∧ ∀ c ∈ s, e ∈ bad c} ≤
            ∫⁻ e in F ⁻¹' A, ∏ c ∈ s, B (ringAt c).label (shellPair c (F e)) ∂P) →
      ∀ᵐ e ∂P, ∀ᶠ N : ℕ in atTop, ∃ S : Finset GridCode, OverlapAtMost ringGeometry M (S.image ringAt) ∧
        ShellCoverage ringGeometry K β a N (Finset.Icc (N : ℤ) (2 * N))
          (fun t => ∃ c, ringAt c = t ∧ e ∉ bad c) (S.image ringAt)

/-- The third mark, which the chart `marks` puts at ∞, lies on the red side of the central loop: the part of the chart
`marks` which the chart `sphere` shows (`I01.EvenRed`). -/
def onRed (v : FieldInput) : Prop := v.1.2 ∈ thirdRed

/-- Both fields at the prototype ring, and the pool. -/
def protoData (v : FieldInput × (Unit → Seeds)) : LocalPair ringWindow × Seeds := (protoPair (chartFields v.1),v.2 ())

/-- T7.24 for all shells with ONE list (pp. 134--135, 139--140), chart `marks`. Given the fields near the shell and its own
pool the vector of the prototype kernels of all members is one of finitely many. The list C holds only what the prototype
shows while ∞ is on the red side; where this never happens C is empty. If ∞ is on the red side, the kernel of a shell with label i
in member e is the entry, for the member m i with sizes divided by 2^i, of a vector in the SAME list. (On the other
event a central loop inside the ring can have its blue side outside; the prototype in the chart `sphere` never shows this.) -/
def ShellCatalogue : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (x : ℕ → RawSurfaceData Ω) (T : ℕ → CostUnits), IsSurfaceFamily x T →
    IsSharedInput (I01.inputLaw (x 0)) → ∀ [∀ e, IsFiniteMeasure (fieldLaw (x e))],
    ∃ C : S14.AtomCatalogue (LocalPair ringWindow × Seeds) (ℕ → ProbabilityMeasure LocalProfiles),
      (∃ κ : Kernel FieldInput (Unit → Seeds), IsPools (x 0) κ ∧
        IsAtomLaw (((inputLaw (x 0)).restrict {v | onRed v}) ⊗ₘ κ) protoData (fun v => protoVector x T v.1) C ∧
        (((inputLaw (x 0)) ⊗ₘ κ).map protoData).restrict {l | 0 < C.count l} ≪
          (((inputLaw (x 0)).restrict {v | onRed v}) ⊗ₘ κ).map protoData) ∧
      ∀ (e : ℕ) (m : ℕ → ℕ), (∀ i, T (m i) = T e ∧
          ∀ j, (x (m i)).primary.scale j = (x e).primary.scale j / 2 ^ i) →
        ∀ s : Finset GridCode, Separated s → (∀ c ∈ s, Free c) →
          ∃ κ : Kernel FieldInput (s → Seeds), IsPools (x e) κ ∧
            ∀ (c : s) (i : ℕ), (ringAt c).label = i → ∀ᵐ v ∂(inputLaw (x e)) ⊗ₘ κ, onRed v.1 →
              ∃ k < C.count (shellPair c (chartFields v.1),v.2 c),
                shellKernel (x e) (T e) c v.1 = C.value (shellPair c (chartFields v.1),v.2 c) k (m i)

/-- One conditional law for both frames (pp. 124--125): the law of all profiles given the embedded input is one function of
what the input shows in the chart, whether 0, 1, ∞ are the points of the chart `sphere` or the three area marks, the third
one red. The
embedding does not look at the finite maps (`IsNeutralEmbedding`), and the three marks are not in `neutralPast`. -/
def FrameKernels : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω) (T : CostUnits), IsSurface .free x → T.Positive →
    HasSurfaceLimits x T → EvenRed (I01.inputLaw x) → ∀ [IsFiniteMeasure x.primary.law],
      ∃ Ψ : Kernel View SurfaceProfiles, IsMarkovKernel Ψ ∧ ∀ g, g ≠ ReadChart.finite →
        ∀ᵐ v ∂I01.inputLaw x, (g = .marks → v.2 ∈ thirdRed) →
          condDistrib (surfaceProfiles g x T) (surfaceInput x) x.primary.law v = Ψ (viewOf g v)

/-- L7.20 products for disjoint rings (pp. 127--128): given the full input the readings of disjoint rings are
independent. -/
def ShellProducts : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω) (T : CostUnits), IsSurface .free x → T.Positive →
    HasSurfaceLimits x T → ∀ [IsFiniteMeasure (fieldLaw x)] (s : Finset GridCode), Separated s → (∀ c ∈ s, Free c) →
    ∀ (D : GridCode → Set LocalProfiles) (A : Set FieldInput), (∀ c, MeasurableSet (D c)) → MeasurableSet A →
      fieldLaw x {ω | fieldInput x ω ∈ A ∧ ∀ c ∈ s, shellReading x T c ω ∈ D c} =
        ∫⁻ v in A, ∏ c ∈ s, shellKernel x T c v (D c) ∂inputLaw x

/-- U8.2-localclass for the actual maps (pp. 138--139): near a compact set without marks the fields of the map have
the null sets of the prototype; the prototype ring has all of them. -/
def SurfaceLocalClass : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω), IsSurface .free x →
    prototypePairLaw ringWindow 4 ≪ (inputLaw x).map (fun v => protoPair (chartFields v)) ∧
    ∀ (W : Window) (R : ℝ), MarkFree (closure (points W)) → closure (points W) ⊆ Metric.ball 0 R →
      (inputLaw x).map (fun v => S16.localFields W (chartFields v)) ≪ prototypePairLaw W R

end CriticalFK.P557
